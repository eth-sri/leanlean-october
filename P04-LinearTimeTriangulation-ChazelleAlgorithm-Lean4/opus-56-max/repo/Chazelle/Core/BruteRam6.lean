module

public import Chazelle.Auto
public import Chazelle.Core.BruteRam5

/-!
# WP-K on the RAM, part 6: the emission decision at a tour vertex

For a tour position `0 < i < 2m` with the vertex `v` (`180035`) and its walk neighbours `a`
(`180036`) and `b` (`180037`), three sign tests (`t₁ : v.y < a.y`, `t₂ : v.y < b.y`,
`t₃ : 0 < det a v b`) and a boolean combination give the two emission bits (`180041` east,
`180042` west), following `emitR` (`cornerS_exec`).
-/

namespace Chazelle.Core.Brute

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

variable {d t W i : ℕ} {c c' : Config} {P : Polygon} {C : Chain}

/-- The combination of the three corner bits `t₁ = 38`, `t₂ = 39`, `t₃ = 40` into the emission
bits `41` (east) and `42` (west). -/
def logicE : Stmt :=
  andS 180043 180038 180039 ;; orS 180047 180038 180039 180048 ;;
  notS 180047 180047 ;; .instr (.addN 180043 180043 180047) ;;
  notS 180040 180040 ;; andS 180049 180043 180040 ;; notS 180047 180043 ;;
  notS 180048 180039 ;; andS 180041 180047 180048 ;;
  orS 180041 180049 180041 180043 ;; andS 180042 180047 180039 ;;
    orS 180042 180049 180042 180043

/-- The write set of the corner decision: the kernel, `180038 … 180043` and `180047 … 180049`. -/
def Bco (r : ℕ) : Bool :=
  Bk r || decide ((180038 ≤ r ∧ r < 180044) ∨ (180047 ≤ r ∧ r < 180050))

attribute [grind =] Bco

section
variable (hd : (180038 ≤ d ∧ d < 180044) ∨ (180047 ≤ d ∧ d < 180050))
include hd

theorem co_one
    (F : FrameB (fun r => decide (r = d)) c c') : FrameB Bco c c' :=
  by grind

theorem co_two (ht : (180038 ≤ t ∧ t < 180044) ∨ (180047 ≤ t ∧ t < 180050))
 (F : FrameB (fun r => decide (r = d ∨ r = t)) c c') : FrameB Bco c c' :=
  by grind

theorem co_bt (F : FrameB (Bt d) c c') :
    FrameB Bco c c' :=
  by grind

end

set_option maxHeartbeats 1000000 in
theorem logicE_exec (hW : 8 ≤ W) (c : Config) (hw : WordsBounded W c)
    (h11 : c.nreg 180011 = 1) (b38 : c.nreg 180038 ≤ 1) (b39 : c.nreg 180039 ≤ 1)
    (b40 : c.nreg 180040 ≤ 1) :
    runs P W logicE c 30 c', FrameB Bco c c' ∧
      c'.nreg 180041 ≤ 1 ∧ c'.nreg 180042 ≤ 1 ∧
      (c'.nreg 180041 = 1 ↔ ((c.nreg 180038 = 1 ↔ c.nreg 180039 = 1) ∧ c.nreg 180040 = 0) ∨
        (¬ (c.nreg 180038 = 1 ↔ c.nreg 180039 = 1) ∧ c.nreg 180039 = 0)) ∧
      (c'.nreg 180042 = 1 ↔ ((c.nreg 180038 = 1 ↔ c.nreg 180039 = 1) ∧ c.nreg 180040 = 0) ∨
        (¬ (c.nreg 180038 = 1 ↔ c.nreg 180039 = 1) ∧ c.nreg 180039 = 1)) := by
  have W2 : 2 ≤ W := by omega
  obtain ⟨c1, k1, e1, hk1, v1, F1⟩ := auto andS_exec (P := P) W2 c hw (d := 180043) _ h11 b38 b39
  have a38 : c1.nreg 180038 = c.nreg 180038 := by grind
  have a39 : c1.nreg 180039 = c.nreg 180039 := by grind
  obtain ⟨c2, k2, e2, hk2, v2, F2⟩ := auto orS_exec (P := P) W2 c1 e1.wb_right (d := 180047)
    (x := 180038) (y := 180039) (t := 180048)
  obtain ⟨c3, k3, e3, hk3, v3, F3⟩ := auto notS_exec (P := P) c2 e2.wb_right (d := 180047)
    (x := 180047)
  have x43 : c3.nreg 180043 = c.nreg 180038 + c.nreg 180039 - 1 := by
    grind
  have x47 : c3.nreg 180047 = 1 - ((c.nreg 180038 + c.nreg 180039) -
      (c.nreg 180038 + c.nreg 180039 - 1)) := by omega
  have e4 := auto Exec.addN (P := P) e3.wb_right 180043 180043 180047
  set c4 := { c3 with nreg := upd c3.nreg 180043 (c3.nreg 180043 + c3.nreg 180047) }
    with hc4
  have EQ : c4.nreg 180043 ≤ 1 ∧ (c4.nreg 180043 = 1 ↔ (c.nreg 180038 = 1 ↔ c.nreg 180039 = 1)) := by
    grind
  have y40 : c4.nreg 180040 = c.nreg 180040 := by
    grind
  obtain ⟨c5, k5, e5, hk5, v5, F5⟩ := auto notS_exec (P := P) c4 (by simpa [hc4] using e4.wb_right)
    (d := 180040) (x := 180040)
  have N5 := not_bit (show c4.nreg 180040 ≤ 1 by rwa [y40])
  rw [← v5, y40] at N5
  have z43 : c5.nreg 180043 = c4.nreg 180043 := by grind
  obtain ⟨c6, k6, e6, hk6, v6, F6⟩ := auto andS_exec (P := P) W2 c5 e5.wb_right (d := 180049)
    (x := 180043) _ _ _ N5.1
  have A6 := and_bit (show c5.nreg 180043 ≤ 1 by rw [z43]; exact EQ.1) N5.1
  rw [← v6, z43, EQ.2, N5.2] at A6
  have z43' : c6.nreg 180043 = c4.nreg 180043 := by grind
  obtain ⟨c7, k7, e7, hk7, v7, F7⟩ := auto notS_exec (P := P) c6 e6.wb_right (d := 180047)
    (x := 180043)
  have N7 := not_bit (show c6.nreg 180043 ≤ 1 by rw [z43']; exact EQ.1)
  rw [← v7, z43', bit_of EQ.1 EQ.2] at N7
  have y39 : c7.nreg 180039 = c.nreg 180039 := by
    grind
  obtain ⟨c8, k8, e8, hk8, v8, F8⟩ := auto notS_exec (P := P) c7 e7.wb_right (d := 180048)
    (x := 180039)
  have N8 := not_bit (show c7.nreg 180039 ≤ 1 by rwa [y39])
  rw [← v8, y39] at N8
  have z47 : c8.nreg 180047 = c7.nreg 180047 := by grind
  obtain ⟨c9, k9, e9, hk9, v9, F9⟩ := auto andS_exec (P := P) W2 c8 e8.wb_right (d := 180041)
    (x := 180047) _ _ _ N8.1
  have A9 := and_bit (show c8.nreg 180047 ≤ 1 by rw [z47]; exact N7.1) N8.1
  rw [← v9, z47, N7.2, N8.2] at A9
  have z49 : c9.nreg 180049 = c6.nreg 180049 := by
    grind
  obtain ⟨c10, k10, e10, hk10, v10, F10⟩ := auto orS_exec (P := P) W2 c9 e9.wb_right (d := 180041)
    (x := 180049) (t := 180043) _ _ _ _
    _ A9.1
  have O10 := or_bit (show c9.nreg 180049 ≤ 1 by rw [z49]; exact A6.1) A9.1
  rw [← v10, z49, A6.2, A9.2] at O10
  have o10 : c10.nreg 180011 = 1 := by grind
  have z47' : c10.nreg 180047 = c7.nreg 180047 := by
    grind
  have y39' : c10.nreg 180039 = c.nreg 180039 := by
    grind
  obtain ⟨c11, k11, e11, hk11, v11, F11⟩ := auto andS_exec (P := P) W2 c10 e10.wb_right (d := 180042)
    (x := 180047) (y := 180039)
  have A11 := and_bit (show c10.nreg 180047 ≤ 1 by rw [z47']; exact N7.1)
    (show c10.nreg 180039 ≤ 1 by rwa [y39'])
  rw [← v11, z47', y39', N7.2] at A11
  have z49' : c11.nreg 180049 = c6.nreg 180049 := by
    rw [auto fr1, auto fr2, z49]
  obtain ⟨c12, k12, e12, hk12, v12, F12⟩ := auto orS_exec (P := P) W2 c11 e11.wb_right (d := 180042) (t := 180043) _ _ _ (by rwd [fr1, o10])
    (by rw [z49']; exact A6.1) A11.1
  have O12 := or_bit (show c11.nreg 180049 ≤ 1 by rw [z49']; exact A6.1) A11.1
  rw [← v12, z49', A6.2, A11.2] at O12
  have g41 : c12.nreg 180041 = c10.nreg 180041 := by
    rw [auto fr2, auto fr1]
  refine ⟨c12, _, e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6 ;; e7 ;; e8 ;; e9 ;; e10 ;;
        e11 ;; e12, by omega, ?_, by rw [g41]; exact O10.1, O12.1, by rw [g41, O10.2],
    by rw [O12.2]⟩
  exact (((((((((((auto co_one _ F1).trans (auto co_two _ _ F2)).trans (auto co_one _ F3)).trans (auto co_one _ (show FrameB (fun r => decide (r = 180043)) c3 c4 by grind))).trans (auto co_one _ F5)).trans (auto co_one _ F6)).trans (auto co_one _ F7)).trans (auto co_one _ F8)).trans
    (auto co_one _ F9)).trans (auto co_two _ _ F10)).trans (auto co_one _ F11)).trans (auto co_two _ _ F12)

/-! ## The corner decision -/

/-- The three tests and the combination. -/
def generalS : Stmt :=
  testS 1 (.v 180035) (.v 180036) (.v 180035) 180038 ;;
    testS 1 (.v 180035) (.v 180037) (.v 180035) 180039 ;;
      testS 2 (.v 180036) (.v 180035) (.v 180037) 180040 ;; logicE

/-- The corner decision: east only at position `0`, west only at position `2m`. -/
def cornerS : Stmt :=
  .ifLtN 180028 180030
    (.ifLtN 180030 180012 generalS (block [.constN 180041 0, .constN 180042 1]))
    (block [.constN 180041 1, .constN 180042 0])

theorem emit_general (hDH : C.P.DistinctHeights)
    (hi : i < 2 * C.m) {t1 t2 t3 : Prop} (h1 : t1 ↔ (vPt C i).2 < (prevPt C i).2)
    (h2 : t2 ↔ (vPt C i).2 < (nextPt C i).2)
    (h3 : t3 ↔ 0 < det (prevPt C i) (vPt C i) (nextPt C i)) :
    (Emit C i d ↔ ((t1 ↔ t2) ∧ ¬ t3) ∨ (¬ (t1 ↔ t2) ∧ (if d = 0 then ¬ t2 else t2))) := by
  have hne := nextPt_ne hDH hi.le
  grind [sig, emitR, Emit]

set_option maxHeartbeats 1000000 in
/-- **The corner decision** at tour position `i ≤ 2m`. -/
theorem cornerS_exec (hG : P.GoodEnv) (hW : P.n + 8 ≤ W)
    (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n) (hi : i ≤ 2 * C.m) (c : Config)
    (hw : WordsBounded W c) (h11 : c.nreg 180011 = 1) (h12 : c.nreg 180012 = 2 * C.m)
    (h28 : c.nreg 180028 = 0) (h30 : c.nreg 180030 = i)
    (h35 : c.nreg 180035 = C.s + C.sideIdx C.sideBeta i)
    (h36 : 0 < i → c.nreg 180036 = C.s + C.sideIdx C.sideBeta (i - 1))
    (h37 : i < 2 * C.m → c.nreg 180037 = C.s + C.sideIdx C.sideBeta (i + 1)) :
    runs P W cornerS c 800 c', FrameB Bco c c' ∧ c'.nreg 180041 ≤ 1 ∧
      c'.nreg 180042 ≤ 1 ∧ (c'.nreg 180041 = 1 ↔ Emit C i 0) ∧
      (c'.nreg 180042 = 1 ↔ Emit C i 1) := by
  have hDH : C.P.DistinctHeights := by rw [hC]; exact (goodShear_epsOf hG.2).2.1
  have hl := (C.sideIdx_le C.sideBeta)
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨c', k, e, hk, q41, q42, R⟩ : runsEq P W (block [.constN 180041 1, .constN 180042 0]) c 2 c',
      c'.nreg 180041 = 1 ∧
        c'.nreg 180042 = 0 ∧ FrameB Bco c c' := by
      exec_block
      all_goals grind
    refine ⟨c', _, auto .ifLtN_false, by omega, R, by omega, by omega,
      ?_, ?_⟩
    · rw [q41]; unfold Emit; rw [emitR_zero hDH, sig_zero]; grind
    · rw [q42]; unfold Emit; rwd [emitR_zero hDH, sig_one]; norm_num
  by_cases hil : i = 2 * C.m
  · subst hil
    obtain ⟨c', k, e, hk, q41, q42, R⟩ : runsEq P W (block [.constN 180041 0, .constN 180042 1]) c 2 c',
      c'.nreg 180041 = 0 ∧
        c'.nreg 180042 = 1 ∧ FrameB Bco c c' := by
      exec_block
      all_goals grind
    refine ⟨c', _, auto .ifLtN_true _
      (auto .ifLtN_false), by omega, R, by omega, by omega, ?_, ?_⟩
    · rw [q41]; unfold Emit; rw [emitR_two_m hDH (sig_cases 0), sig_zero]; norm_num
    · rw [q42]; unfold Emit; rwd [emitR_two_m hDH (sig_cases 1), sig_one]; simp
  -- the general case
  have lk : C.s + C.sideIdx C.sideBeta i < P.n := by grind
  have lp : C.s + C.sideIdx C.sideBeta (i - 1) < P.n := by grind
  have ln : C.s + C.sideIdx C.sideBeta (i + 1) < P.n := by grind
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, b38, t38⟩ := auto testV_exec hG _ (op := 1) _ (d := 180038) _
    _ _ c hw h35 (auto h36) h35 lk lp lk
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, b39, t39⟩ := auto testV_exec hG _ (op := 1) _
    (r₁ := 180035) (r₂ := 180037) (r₃ := 180035) (d := 180039) _
    _ _ c₁ e₁.wb_right _
    _ _ lk ln lk
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, b40, t40⟩ := auto testV_exec hG _ (op := 2) _
    (r₁ := 180036) (r₂ := 180035) (r₃ := 180037) (d := 180040) _
    _ _ c₂ e₂.wb_right
    _
    _
    _ lp lk ln
  have r38 : c₃.nreg 180038 = c₁.nreg 180038 := by grind
  have r39 : c₃.nreg 180039 = c₂.nreg 180039 := by grind
  obtain ⟨c₄, k₄, e₄, hk₄, F₄, b41, b42, t41, t42⟩ := auto logicE_exec (P := P) _ c₃
    e₃.wb_right
  rw [r38, r39] at t41 t42
  simp only [SignTest] at t38 t39 t40
  -- geometric points
  have ev : P.sheared.vtx (C.s + C.sideIdx C.sideBeta i) = vPt C i :=
    auto vtxQ
  have ep : P.sheared.vtx (C.s + C.sideIdx C.sideBeta (i - 1)) = prevPt C i := by
    rw [auto vtxQ]; unfold prevPt; grind
  have en : P.sheared.vtx (C.s + C.sideIdx C.sideBeta (i + 1)) = nextPt C i := by
    rw [auto vtxQ]; unfold nextPt; grind
  rw [ev, ep] at t38
  rw [ev, en] at t39
  rw [ev, ep, en] at t40
  refine ⟨c₄, _, auto .ifLtN_true _ (auto .ifLtN_true _
        (e₁ ;; e₂ ;; e₃ ;; e₄)), by omega, (((auto co_bt _ F₁).trans (auto co_bt _ F₂)).trans
    (auto co_bt _ F₃)).trans F₄, b41, b42, ?_, ?_⟩
  · rw [t41, auto emit_general, ite_eq_left rfl, show c₃.nreg 180040 = 0 ↔ ¬ c₃.nreg 180040 = 1 by omega, show c₂.nreg 180039 = 0 ↔ ¬ c₂.nreg 180039 = 1 by omega]
  · rw [t42, auto emit_general, auto ite_eq_right, show c₃.nreg 180040 = 0 ↔ ¬ c₃.nreg 180040 = 1 by omega]
