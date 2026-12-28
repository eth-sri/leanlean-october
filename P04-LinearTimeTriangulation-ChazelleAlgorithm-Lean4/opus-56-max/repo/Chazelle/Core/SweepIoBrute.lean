module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoBruteLoop
public import Chazelle.Core.SweepIoBruteShot

/-!
# The sweep RAM (WP-D), answers: the brute-force shot (`BruteSpec`)

`bruteS sh`: copy the normalised arcs of `N₁` to fresh memory (`bLoop`), then shoot from the
symbolic point in `sO` at all of them in the model of `C₁` (model descriptor `sw 30`) and offer
the hit with tag `0` (`symShot`, chain descriptor `sw 20`).

**`bruteSpec : BruteSpec`.**  Soundness: the hit is a walk point at the height of `z`, not above
the top of `C₁`, hence a point of `C₁` or of the box (`walk_hit_onCB`).  Completeness: the arcs of
`N₁` cover the whole walk, so the exit point of a free ray lies on them (`exit_in_arcs`); the
arcs are off the domain, so the first hit of the shot is the first hit of `C₁`.
-/

namespace Chazelle.Core.SweepIo

open Machine SweepRam SweepPrim
open Chazelle.Visibility (rayPt)

@[expose] public section

/-- **The brute-force shot.** -/
def bruteS (sh : Stmt) : Stmt := bLoop ;; symShot sh (sw 30) bBase bN (sw 20) K0

/-- The cost constant. -/
def bruteK : ℕ := 600000

attribute [grind =] bruteK

theorem brute_cost (A Fg : ℕ) : bLoopK A + symShotK Fg A ≤ bruteK * (A + 1) * (Fg + 1) := by
  unfold bLoopK symShotK ShotList.shotCost bArcK offerK bruteK
  grind

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The brute-force shot meets its contract.** -/
theorem bruteSpec : BruteSpec := by
  refine ⟨bruteS, bruteK, ?_⟩
  intro sh Bs F X Ok hsh hBs hXl P W c₀ c J H N₁ N₂ E L s z hA hI hs hsl hz hzC hz1 hz2 hzt
    hbL hacc hroom
  have hcost := brute_cost N₁.arcs.length (F (c₀.nreg (sw 5)))
  have hP : J.left.P.Simple := hA.hP
  have hNF := hA.hNF₁
  have hroom' : c.nreg ALLOC + (bLoopK N₁.arcs.length + symShotK (F (c₀.nreg (sw 5))) N₁.arcs.length) ≤ W := by
    omega
  refine (IRS.seq (auto bLoop_irs hI hA.hK (hA.ctxL hI) hP hNF (hA.hN₁.transport fun a ha => hI.hm a (by have := hA.hE; omega))
    (auto hI.hin) (hA.hE.trans hI.hA)) ?_).mono
    hcost fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' hBW
  obtain ⟨w1, w2, -, w4, -, w6, w7, w8, w9⟩ := hBW
  have_nb
  have keep : ∀ j, j < 10000 → ¬ BSet (sw j) → c₁.nreg (sw j) = c.nreg (sw j) := by grind
  have d1 : c₁.nreg qD = c.nreg qD := keep 3212 (by norm_num) (by grind)
  have hK0 := (hA.hK.fix hI₁).1
  refine (symShot_irs hsh hBs hXl hI₁ hA.hK hA.hG hA.hWh hA.hX hA.hcap hA.hOk₁
    (hA.mdL hI₁) hA.hostReg (hA.ctxL hI₁) (by
      intro j hj
      rw [w4] at hj
      rw [w1, w7 j hj]
      exact nArc_piece hP hNF hA.hsg₁ hj) (by omega) (symPtIn_copy hs (keep 3231 (by norm_num) (by grind))
      (keep 3232 (by norm_num) (by grind))
      (keep 3233 (by norm_num) (by grind))) hsl hz (auto mem_dom_of J.left) hz1 hz2 hzt
    (show AccOK P accA (J.ModB (c.nreg bL) (c.nreg bR)) J.whole.radius z
      (dirOf (c₁.nreg qD)) L c₁ by rw [d1]; exact hacc.transport fun j hj => by
                                                     have e : accA + j = sw (2000 + j) := by grind
                                                     grind) (by omega) (by grind [Merge.Junction.ModB]) rfl
    (by grind)
    (by rw [w4]; omega)).mono (by grind) ?_
  rintro c' ⟨L', hacc', hL', hcomp, k2, hA2⟩
  rw [d1] at hacc' hcomp hL'
  refine ⟨⟨L', hacc', ?_, fun τ hτ => ?_, fun hf => ?_⟩, ?_, ?_, by grind⟩
  · rcases hL' with rfl | ⟨τ, rfl, -⟩
    all_goals grind
  · rcases hL' with rfl | ⟨τ', rfl, hτ0⟩
    all_goals grind
  · refine hcomp hf ?_
    obtain ⟨p, t, hp, ht0, ht1, ⟨j, hj, hin⟩, hpt⟩ :=
      exit_in_arcs J.left hP hNF (dirOf_cases _) hzt hf
    refine ⟨p, t, hp, ht0, ht1, ⟨j, by omega, ?_⟩, by grind, hpt.symm⟩
    rw [w1, w7 j hj]
    obtain ⟨⟨hps, -⟩, ⟨hpe, -⟩⟩ := auto arc_end_facts
    unfold_nArc
    omega
  · intro r hr h1 h2 h3 hrA
    rw [auto k2 r]
    exact w9 r hr (fun h => by unfold BSet sw at h; unfold sw at h1 h3; omega) hrA
  all_goals grind
