module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvWinM2
public import Chazelle.Core.RestoreFPGood

/-!
# The sweep (WP-D), stage 3: the window of the event loop (task C1)

**`winTask : WinTask`** (contract in `SweepEvTasks.lean`, section C).  The program `win`: the key
read in the walk of `C₁` (`wKeyS`), double identification in `N₁` (`locS`), the located arc
(`arcS`), the chord count (`cntS`), the arc after the key and the window end (`bodyS`), and the
gather of the arcs of its region (`gatherS`); cost `κW D · (TLR + 1)`.
-/

namespace Chazelle.Core.SweepEv

open Machine Programs SweepIo SweepRam
open Chazelle.Chain (sideInArc)

@[expose] public section

/-! ## The program -/

variable {d₀ eE hE D r a a' W K T G q : ℕ}

def cntS : Stmt := .instr (.loadN wCh (sw 3))

/-- **The window computation.** -/
def win : Stmt := wKeyS ;; locS ;; arcS ;; cntS ;; bodyS ;; gatherS

/-- The cost factor of the window (`D` the degree bound of `N₁`). -/
def κW (D : ℕ) : ℕ := 30000 + 22062 * (D + 1)

attribute [grind =] κW

theorem DecOut.congr {J : Merge.Junction} {Pw : Prop} {c c' : Config}
    (h : DecOut J Pw d₀ eE hE c) (hX : c'.nreg wX = c.nreg wX) (hE' : c'.nreg wE = c.nreg wE)
    (hH : c'.nreg wH = c.nreg wH) : DecOut J Pw d₀ eE hE c' := by
  grind [DecOut]

theorem gatherK_single_le {M : Model} {Q : Polygon} {N : NF} (hM : WalkAx M) (hNF : M.IsNF Q N)
 (hD : M.DegLe (N.F M Q) D) (hr : r < N.nRegions) :
    gatherK N [r] ≤ 33 + 22062 * (D + 1) := by
  have := auto Restore.region_arcs_le
  grind [gatherK]


theorem win_cost (T D : ℕ) : 12 + ((5500 * (T + 1) + 9) + (16 + (1 + (22100 +
    ((33 + 22062 * (D + 1)) + 10))))) ≤ κW D * (T + 1) := by
  unfold κW; grind

theorem win_room_body (hroom : a + K ≤ W)
    (hc : 12 + ((5500 * (T + 1) + 9) + (16 + (1 + (22100 + G)))) ≤ K) (ha : a' = a) :
    a' + 22100 ≤ W := by omega

theorem wr_of_gathW (h : GathW q) : WR q := by
  grind

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **Task C1: the window.** -/
theorem winTask : WinTask := by
  refine ⟨win, κW, ?_⟩
  intro sh Bs F X Ok P W c₀ c J N₁ N₂ E hI hpw hL hroom
  have hP₁ : J.left.P.Simple := E.hP
  have hNF := E.hNF₁
  obtain ⟨hoff, hkdE, hgap0, hψ0, hm0, hv0, hpar, hpt⟩ := key_map E.hP hpw hL
  have hcost0 := win_cost (c₀.nreg TLR) (c₀.nreg (sw 6))
  generalize hKdef : κW (c₀.nreg (sw 6)) * (c₀.nreg TLR + 1) = K at hroom hcost0 ⊢
  refine IRS.mono (IRS.seq (wKeyS_irs hI E.hM hpw.1 E.hP E.hWn hkdE) ?_) hcost0 fun _ h => h
  rintro c₁ hI₁ - - ⟨v1D, v1E, o1, m1⟩
  have a1 : c₁.nreg ALLOC = c.nreg ALLOC := by grind
  have k1H : c₁.nreg kH = c.nreg kH := by grind
  have hpx1 : J.left.model.ProperPos P.sheared P.n ⟨c₁.nreg wE1, c₁.nreg kH⟩ := by
    rw [v1E, k1H]
    exact ⟨by rw [hpar]; exact hpw.2.1.1, by rw [hpar]; exact hpw.2.1.2.1, hpw.2.1.2.2⟩
  -- double identification
  refine IRS.seq (locS_irs E hI₁ (by rw [v1E]; exact Nat.mod_lt _ (by rw [win_n₁_eq]; omega)) hpx1) ?_
  rintro c₂ hI₂ - - ⟨ho2, hl1, hl2, k2, m2⟩
  have e2 : agreesOn q c₂ c₁, 240000 ≤ q → q < 250000 → q ≠ wO := fun q h1 h2 h3 =>
    k2 q (not_oracle_sw h1 h2) h3
  have a2 : c₂.nreg ALLOC = c.nreg ALLOC := by
    rw [auto k2 _ _ (by rne), a1]
  -- the located arc
  have hNT := win_nt E hI₂
  obtain ⟨b7, b4A, b6A⟩ := NFLoc.nfWithin_bounds hNT hNF (arcs_pos hP₁ hNF)
  obtain ⟨-, -, hTB, -⟩ := win_tab E hI₂
  have hAc := hI₂.hA
  refine IRS.seq (auto arcS_irs hI₂ (E.hK.fix hI₂) hNF hNT.nfAt) ?_
  rintro c₃ hI₃ - - ⟨r1, r2, r3, r4, k3, m3⟩
  have eO3 : c₃.nreg wO = c₂.nreg wO := k3 _ (by rne) (by rne) (by rne) (by rne) (by rne)
  -- the chord count
  refine IRS.seq (win_irs_load hI₃ ((by grind))) ?_
  rintro c₄ hI₄ - - ⟨v4, k4, m4⟩
  have e4 : agreesOn q c₄ c₁, (q = wE1 ∨ q = kH ∨ q = wD) := by
    intro q hq
    have hq' : 240000 ≤ q ∧ q < 250000 ∧ q ≠ wO ∧ q ≠ wT ∧ q ≠ wA ∧ q ≠ wR ∧ q ≠ wEE ∧
        q ≠ wEH ∧ q ≠ wCh := by
      rcases hq with h | h | h <;> subst h <;>
        simp only [sw, wE1, kH, wD, wO, wT, wA, wR, wEE, wEH, wCh] <;> omega
    grind
  have hE4 : c₄.nreg wE1 = ke₁ J (c.nreg kE) := by grind
  have hH4 : c₄.nreg kH = c.nreg kH := by grind
  have hO4 : c₄.nreg wO = c₂.nreg wO := by grind
  have a4 : c₄.nreg ALLOC = c.nreg ALLOC := by
    rw [k4 _ (by rne), k3 _ (by rne) (by rne) (by rne) (by rne) (by rne), a2]
  have hl1' := hl1
  have hl2' := hl2
  rw [← show (⟨c₄.nreg wE1, c₄.nreg kH⟩ : WPos) = ⟨c₁.nreg wE1, c₁.nreg kH⟩ by
      grind, ← hO4] at hl1' hl2'
  have hnoA : bandOf ALLOC ∉ oracleBands := fun h => alloc_not_io (oracle_sub h)
  have hwA : ¬ WR ALLOC := by grind
  refine IRS.seq (auto bodyS_irs E hI₄ (by rw [hE4]; exact Nat.mod_lt _ (by rw [win_n₁_eq]; omega)) _ (by rw [hE4, hH4]; exact key6 E.hP hpw hL)
    _ (by
      rw [hO4]
      refine_script_2
      all_goals grind) hl1' hl2' (by rw [v4, k3 _ (by rne) (by rne) (by rne) (by rne) (by rne), m3]; exact hNT.nfAt.1) (auto win_room_body)) ?_
  rintro c₅ hI₅ - - ⟨o', ho', ⟨w1, w2, w3, w4⟩, hne5, hemp5, k5, m5⟩
  have hR : c₅.nreg wR < N₁.nRegions := by
    rw [w2]; exact (arc_mem_region hNF (NFLoc.seq_lt hNF ho')).1
  have a5 : c₅.nreg ALLOC = c.nreg ALLOC := by grind
  have hgk := gatherK_single_le (walkAx_of_goodModel (auto Or.inl)) hNF E.hdeg₁ hR
  refine (auto gatherS_irs).mono (by omega) ?_
  rintro c₆ ⟨g1, g2, g3, g4, g5, g6⟩
  have ng : ∀ q, (q = wX ∨ q = wE ∨ q = wH) → ¬ GathW q := by
    intro q hq h'
    unfold GathW GSet at h'
    rcases hq with h | h | h <;> subst h <;>
      simp only [wX, wE, wH, gL, gC, gNF, wGB, wGK, sw] at h' <;> omega
  have kg : agreesOn q c₆ c₅, (q = wX ∨ q = wE ∨ q = wH) := by
    intro q hq
    have h1 : 240000 ≤ q ∧ q < 250000 ∧ q ≠ ALLOC := by
      rcases hq with h | h | h <;> grind <;> grind <;> omega
    exact g6 q (not_oracle_sw h1.1 h1.2.1) (ng q hq) h1.2.2
  have hu4 : (⟨c₄.nreg wE1, c₄.nreg kH⟩ : WPos) = ⟨ke₁ J (c.nreg kE), c.nreg kH⟩ := by
    grind
  rw [show J.left.model.key P.sheared ⟨c₄.nreg wE1, c₄.nreg kH⟩ =
      J.left.model.key P.sheared ⟨ke₁ J (c.nreg kE), c.nreg kH⟩ by grind, hu4, show c₄.nreg wD = kd J (c.nreg kE) by grind] at hne5
  obtain ⟨wm1, wm2, wm3⟩ := auto win_math E hpw hL ho' (c' := c₆)
    fun hF => ⟨by grind, auto (hne5 hF).2.congr⟩
  rw [← w2] at wm3
  refine ⟨[c₅.nreg wR], by simp, fun r hr => by rw [List.mem_singleton.1 hr]; omega, g2,
    by omega, g3, g4, wm1, wm2, wm3, fun a ha => ?_, fun r hr hw hra => ?_⟩
  · grind
  · rw [g6 r hr (fun h => hw (wr_of_gathW h)) hra, k5 r hr hw,
      k4 r (ne_of_wr hw (wr_sw (by norm_num) (by norm_num))),
      k3 r (ne_of_wr hw (wr_sw (by norm_num) (by norm_num))) (ne_of_wr hw (wr_sw (by norm_num) (by norm_num)))
        (ne_of_wr hw (wr_sw (by norm_num) (by norm_num))) (ne_of_wr hw (wr_sw (by norm_num) (by norm_num)))
        (ne_of_wr hw (wr_sw (by norm_num) (by norm_num))),
      k2 r hr (ne_of_wr hw (wr_sw (by norm_num) (by norm_num))),
      o1 r (ne_of_wr hw (wr_sw (by norm_num) (by norm_num))) (ne_of_wr hw (wr_sw (by norm_num) (by norm_num)))]
