module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.BruteRam1

/-!
# WP-K on the RAM, part 2: the orientation bit and the descriptor

* `bitS`: the orientation bit `sideBeta` of the chain (`0` if the top is the first vertex, else
  six sign tests and a boolean combination computed with `+` and truncated `-`: `x ∧ y = x + y - 1`,
  `x ∨ y = x + y - (x + y - 1)`, `¬ x = 1 - x`);
* `sS`: the tour start `S = sideS sideBeta`;
* `descS`: the host `Host.whole n` at `A₀` and the model descriptor at `A₀ + 4`.
-/

namespace Chazelle.Core.Brute

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

variable {d q t x y W op r₁ r₂ r₃ x₁ x₂ x₃ r : ℕ} {c c' : Config} {P : Polygon} {C : Chain}

/-- The whole host describes the polygon itself. -/
theorem poly_whole (Q : Polygon) (hQ : 1 ≤ Q.n) : (Host.whole Q.n).poly Q = Q := by
  cases Q with
  | mk l =>
    unfold_poly
    rw [hn]
    apply List.ext_getElem
    · grind
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      rwd [Nat.mod_eq_of_lt]
      simp only [SymPt.eval, Polygon.vtx]
      grind

/-! ## The boolean combination of the orientation bit -/

/-- `bit := (d₊ ∧ bx ∧ ax) ∨ (¬d₊ ∧ ¬d₀ ∧ (bx ∨ ax)) ∨ (d₀ ∧ by ∧ bx) ∨ (d₀ ∧ by')`, from the
bits `d₊ = 63, d₀ = 64, bx = 65, ax = 66, by = 67, by' = 68`. -/
def logicB : Stmt :=
  andS 180069 180063 180065 ;; andS 180069 180069 180066 ;;
  notS 180070 180063 ;; notS 180071 180064 ;; andS 180070 180070 180071 ;;
  orS 180071 180065 180066 180072 ;; andS 180070 180070 180071 ;;
  andS 180071 180064 180067 ;; andS 180071 180071 180065 ;;
  andS 180072 180064 180068 ;; orS 180073 180069 180070 180074 ;;
  orS 180073 180073 180071 180074 ;; orS 180014 180073 180072 180074

/-- The write set of `logicB`. -/
def Blog (r : ℕ) : Bool := decide (180069 ≤ r ∧ r < 180075) || decide (r = 180014)

attribute [grind =] Blog

theorem fr1 (F : FrameB (fun r => decide (r = d)) c c')
    (hq : q ≠ d) : c'.nreg q = c.nreg q := by grind

theorem fr2 (F : FrameB (fun r => decide (r = d ∨ r = t)) c c')
    (hq : q ≠ d) (hq' : q ≠ t) : c'.nreg q = c.nreg q := by grind

section
variable (hd : Blog d = true)
include hd

theorem frLog1
    (F : FrameB (fun r => decide (r = d)) c c') : FrameB Blog c c' :=
  by grind

theorem frLog2 (ht : Blog t = true)
    (F : FrameB (fun r => decide (r = d ∨ r = t)) c c') : FrameB Blog c c' :=
  by grind

end

section
variable (hx : x ≤ 1)
include hx

theorem and_bit (hy : y ≤ 1) :
    x + y - 1 ≤ 1 ∧ (x + y - 1 = 1 ↔ x = 1 ∧ y = 1) := by omega

theorem or_bit (hy : y ≤ 1) :
    (x + y) - (x + y - 1) ≤ 1 ∧ ((x + y) - (x + y - 1) = 1 ↔ x = 1 ∨ y = 1) := by omega

theorem not_bit : 1 - x ≤ 1 ∧ (1 - x = 1 ↔ x = 0) := by omega

end

theorem logicB_exec (hW : 8 ≤ W) (c : Config) (hw : WordsBounded W c)
    (h11 : c.nreg 180011 = 1) (b63 : c.nreg 180063 ≤ 1) (b64 : c.nreg 180064 ≤ 1)
    (b65 : c.nreg 180065 ≤ 1) (b66 : c.nreg 180066 ≤ 1) (b67 : c.nreg 180067 ≤ 1)
    (b68 : c.nreg 180068 ≤ 1) :
    runsEq P W logicB c 28 c', FrameB Blog c c' ∧
      c'.nreg 180014 ≤ 1 ∧
      (c'.nreg 180014 = 1 ↔
        (c.nreg 180063 = 1 ∧ c.nreg 180065 = 1 ∧ c.nreg 180066 = 1) ∨
        (c.nreg 180063 = 0 ∧ c.nreg 180064 = 0 ∧ (c.nreg 180065 = 1 ∨ c.nreg 180066 = 1)) ∨
        (c.nreg 180064 = 1 ∧ c.nreg 180067 = 1 ∧ c.nreg 180065 = 1) ∨
        (c.nreg 180064 = 1 ∧ c.nreg 180068 = 1)) := by
  have W2 : 2 ≤ W := by omega
  -- A = d₊ ∧ bx ∧ ax
  obtain ⟨c1, k1, e1, hk1, v1, F1⟩ := auto andS_exec (P := P) W2 c hw (d := 180069) _ h11 b63 b65
  have B1 := and_bit b63 b65
  rw [← v1] at B1
  have a66 : c1.nreg 180066 = c.nreg 180066 := by grind
  obtain ⟨c2, k2, e2, hk2, v2, F2⟩ := auto andS_exec (P := P) W2 c1 e1.wb_right (d := 180069) (y := 180066) _ _ B1.1
  have B2 := and_bit B1.1 (show c1.nreg 180066 ≤ 1 by rwa [a66])
  rw [← v2, a66, B1.2] at B2
  have r63 : c2.nreg 180063 = c.nreg 180063 := by grind
  -- B = ¬d₊ ∧ ¬d₀ ∧ (bx ∨ ax)
  obtain ⟨c3, k3, e3, hk3, v3, F3⟩ := auto notS_exec (P := P) c2 e2.wb_right (d := 180070)
    (x := 180063)
  have B3 := not_bit (show c2.nreg 180063 ≤ 1 by rwa [r63])
  rw [← v3, r63] at B3
  have r64 : c3.nreg 180064 = c.nreg 180064 := by
    grind
  obtain ⟨c4, k4, e4, hk4, v4, F4⟩ := auto notS_exec (P := P) c3 e3.wb_right (d := 180071)
    (x := 180064)
  have B4 := not_bit (show c3.nreg 180064 ≤ 1 by rwa [r64])
  rw [← v4, r64] at B4
  have r70 : c4.nreg 180070 = c3.nreg 180070 := by grind
  obtain ⟨c5, k5, e5, hk5, v5, F5⟩ := auto andS_exec (P := P) W2 c4 e4.wb_right (d := 180070)
    (x := 180070) _ _ _ B4.1
  have B5 := and_bit (show c4.nreg 180070 ≤ 1 by rw [r70]; exact B3.1) B4.1
  rw [← v5, r70, B3.2, B4.2] at B5
  have r65 : c5.nreg 180065 = c.nreg 180065 := by
    grind
  have r66 : c5.nreg 180066 = c.nreg 180066 := by
    grind
  obtain ⟨c6, k6, e6, hk6, v6, F6⟩ := auto orS_exec (P := P) W2 c5 e5.wb_right (d := 180071)
    (x := 180065) (y := 180066) (t := 180072)
  have B6 := or_bit (show c5.nreg 180065 ≤ 1 by rwa [r65])
    (show c5.nreg 180066 ≤ 1 by rwa [r66])
  rw [← v6, r65, r66] at B6
  have o6 : c6.nreg 180011 = 1 := by grind
  have r70' : c6.nreg 180070 = c5.nreg 180070 := by grind
  obtain ⟨c7, k7, e7, hk7, v7, F7⟩ := auto andS_exec (P := P) W2 c6 e6.wb_right (d := 180070)
    (x := 180070) _ o6 _ B6.1
  have B7 := and_bit (show c6.nreg 180070 ≤ 1 by rw [r70']; exact B5.1) B6.1
  rw [← v7, r70', B5.2, B6.2] at B7
  have o7 : c7.nreg 180011 = 1 := by rwd [fr1, o6]
  -- C = d₀ ∧ by ∧ bx
  have s64 : c7.nreg 180064 = c.nreg 180064 := by
    rw [auto fr1, auto fr2, auto fr1,
      auto fr1, r64]
  have s67 : c7.nreg 180067 = c.nreg 180067 := by
    rw [auto fr1, auto fr2, auto fr1,
      auto fr1, auto fr1, auto fr1, auto fr1]
  obtain ⟨c8, k8, e8, hk8, v8, F8⟩ := auto andS_exec (P := P) W2 c7 e7.wb_right (d := 180071) _ o7 (by rwa [s64]) (by rwa [s67])
  have B8 := and_bit (show c7.nreg 180064 ≤ 1 by rwa [s64])
    (show c7.nreg 180067 ≤ 1 by rwa [s67])
  rw [← v8, s64, s67] at B8
  have o8 : c8.nreg 180011 = 1 := by rwd [fr1, o7]
  have s65 : c8.nreg 180065 = c.nreg 180065 := by
    rw [auto fr1, auto fr1, auto fr2, r65]
  obtain ⟨c9, k9, e9, hk9, v9, F9⟩ := auto andS_exec (P := P) W2 c8 e8.wb_right (d := 180071) _ o8 B8.1 (by rwa [s65])
  have B9 := and_bit B8.1 (show c8.nreg 180065 ≤ 1 by rwa [s65])
  rw [← v9, s65, B8.2] at B9
  have o9 : c9.nreg 180011 = 1 := by rwd [fr1, o8]
  -- D = d₀ ∧ by'
  have t64 : c9.nreg 180064 = c.nreg 180064 := by
    rw [auto fr1, auto fr1, s64]
  have t68 : c9.nreg 180068 = c.nreg 180068 := by
    rw [auto fr1, auto fr1, auto fr1,
      auto fr2, auto fr1, auto fr1, auto fr1,
      auto fr1, auto fr1]
  obtain ⟨c10, k10, e10, hk10, v10, F10⟩ := auto andS_exec (P := P) W2 c9 e9.wb_right (d := 180072) _ o9 (by rwa [t64]) (by rwa [t68])
  have B10 := and_bit (show c9.nreg 180064 ≤ 1 by rwa [t64])
    (show c9.nreg 180068 ≤ 1 by rwa [t68])
  rw [← v10, t64, t68] at B10
  have o10 : c10.nreg 180011 = 1 := by rwd [fr1, o9]
  -- the disjunction
  have x69 : c10.nreg 180069 = c2.nreg 180069 := by
    rw [auto fr1, auto fr1, auto fr1, auto fr1,
      auto fr2, auto fr1, auto fr1, auto fr1]
  have x70 : c10.nreg 180070 = c7.nreg 180070 := by
    rw [auto fr1, auto fr1, auto fr1]
  obtain ⟨c11, k11, e11, hk11, v11, F11⟩ := auto orS_exec (P := P) W2 c10 e10.wb_right (d := 180073) (t := 180074) _ _ _ o10
    (by rw [x69]; exact B2.1) (by rw [x70]; exact B7.1)
  have B11 := or_bit (show c10.nreg 180069 ≤ 1 by rw [x69]; exact B2.1)
    (show c10.nreg 180070 ≤ 1 by rw [x70]; exact B7.1)
  rw [← v11, x69, x70, B2.2, B7.2] at B11
  have o11 : c11.nreg 180011 = 1 := by rwd [fr2, o10]
  have y71 : c11.nreg 180071 = c9.nreg 180071 := by
    rw [auto fr2, auto fr1]
  obtain ⟨c12, k12, e12, hk12, v12, F12⟩ := auto orS_exec (P := P) W2 c11 e11.wb_right (d := 180073) (t := 180074) _ _ _ o11
    B11.1 (by rw [y71]; exact B9.1)
  have B12 := or_bit B11.1 (show c11.nreg 180071 ≤ 1 by rw [y71]; exact B9.1)
  rw [← v12, y71, B11.2, B9.2] at B12
  have y72 : c12.nreg 180072 = c10.nreg 180072 := by
    rw [auto fr2, auto fr2]
  obtain ⟨c13, k13, e13, hk13, v13, F13⟩ := auto orS_exec (P := P) W2 c12 e12.wb_right (d := 180014) (t := 180074) _ _ _ (by rwd [fr2, o11])
    B12.1 (by rw [y72]; exact B10.1)
  have B13 := or_bit B12.1 (show c12.nreg 180072 ≤ 1 by rw [y72]; exact B10.1)
  rw [← v13, y72, B12.2, B10.2] at B13
  refine ⟨c13, _, e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6 ;;
      e7 ;; e8 ;; e9 ;; e10 ;; e11 ;; e12 ;; e13, by subst_vars; rfl, ?_, B13.1, ?_⟩
  · exact ((((((((((((auto frLog1 _ F1).trans (auto frLog1 _ F2)).trans (auto frLog1 _ F3)).trans (auto frLog1 _ F4)).trans (auto frLog1 _ F5)).trans (auto frLog2 _ _ F6)).trans (auto frLog1 _ F7)).trans
      (auto frLog1 _ F8)).trans (auto frLog1 _ F9)).trans (auto frLog1 _ F10)).trans (auto frLog2 _ _ F11)).trans (auto frLog2 _ _ F12)).trans (frLog2 (by decide) (by decide) F13)
  · rw [B13.2]; simp only [and_assoc, or_assoc]

/-! ## The orientation bit -/

/-- The six tests and the combination (top index `T > 0`). -/
def bitGen : Stmt :=
  block [.addN 180060 180000 180013, .subN 180061 180060 180011, .addN 180062 180060 180011] ;;
    .ifLtN 180062 180010 .skip (.instr (.constN 180062 0)) ;;
    testS 2 (.v 180061) (.v 180060) (.v 180062) 180063 ;;
    testS 3 (.v 180061) (.v 180060) (.v 180062) 180064 ;;
    testS 0 (.v 180060) (.v 180062) (.v 180060) 180065 ;;
    testS 0 (.v 180061) (.v 180060) (.v 180060) 180066 ;;
    testS 1 (.v 180060) (.v 180062) (.v 180060) 180067 ;;
    testS 1 (.v 180062) (.v 180060) (.v 180060) 180068 ;; logicB

/-- The orientation bit. -/
def bitS : Stmt := .ifLtN 180028 180013 bitGen (.instr (.constN 180014 0))

/-- The write set of `bitS`: the kernel and `180014`, `180060 … 180074`. -/
def Bbit (r : ℕ) : Bool := Bk r || decide (r = 180014 ∨ (180060 ≤ r ∧ r < 180075))

attribute [grind =] Bbit

/-- A test on three vertices held in registers. -/
theorem testV_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
    (hop : op ≤ 3) (h₁ : r₁ < 10000 ∨ 10500 ≤ r₁) (h₂ : r₂ < 10000 ∨ 10500 ≤ r₂)
    (h₃ : r₃ < 10000 ∨ 10500 ≤ r₃) (c : Config) (hw : WordsBounded W c)
    (e₁ : c.nreg r₁ = x₁) (e₂ : c.nreg r₂ = x₂) (e₃ : c.nreg r₃ = x₃) (l₁ : x₁ < P.n)
    (l₂ : x₂ < P.n) (l₃ : x₃ < P.n) :
    runs P W (testS op (.v r₁) (.v r₂) (.v r₃) d) c 245 c', FrameB (Bt d) c c' ∧ c'.nreg d ≤ 1 ∧
      (c'.nreg d = 1 ↔ SignTest op (P.sheared.vtx x₁) (P.sheared.vtx x₂) (P.sheared.vtx x₃)) := by
  obtain ⟨c'⟩ := testS_exec hG hW hop (x := .v r₁) (y := .v r₂)
    (z := .v r₃) (d := d) h₁ h₂ h₃ c hw (by grind [SymPt.Lt, Src.pt])
    (by grind [SymPt.Lt, Src.pt]) (by grind [SymPt.Lt, Src.pt])
  grind [SymPt.eval, Src.pt]

theorem bt_keep (F : FrameB (Bt d) c c') (hr : r < 10000 ∨ 10500 ≤ r)
    (hd : r ≠ d) : c'.nreg r = c.nreg r := by
  grind

theorem bit_of {p : Prop} (hb : x ≤ 1) (h : x = 1 ↔ p) : (x = 0 ↔ ¬ p) := by
  grind

/-- The orientation bit in terms of the sign tests of `bitGen`. -/
theorem sideBeta_tests (hG : P.GoodEnv) (hC : C.P = P.sheared)
    (hsn : C.s + C.m + 1 ≤ P.n) (hT0 : 0 < C.topIdx) :
    C.sideBeta = true ↔
      (0 < det (P.sheared.vtx (C.s + C.topIdx - 1)) (P.sheared.vtx (C.s + C.topIdx))
          (P.sheared.vtx ((C.s + C.topIdx + 1) % P.n)) ∧
        (P.sheared.vtx (C.s + C.topIdx)).1 < (P.sheared.vtx ((C.s + C.topIdx + 1) % P.n)).1 ∧
        (P.sheared.vtx (C.s + C.topIdx - 1)).1 < (P.sheared.vtx (C.s + C.topIdx)).1) ∨
      (¬ 0 < det (P.sheared.vtx (C.s + C.topIdx - 1)) (P.sheared.vtx (C.s + C.topIdx))
          (P.sheared.vtx ((C.s + C.topIdx + 1) % P.n)) ∧
        ¬ det (P.sheared.vtx (C.s + C.topIdx - 1)) (P.sheared.vtx (C.s + C.topIdx))
          (P.sheared.vtx ((C.s + C.topIdx + 1) % P.n)) = 0 ∧
        ((P.sheared.vtx (C.s + C.topIdx)).1 < (P.sheared.vtx ((C.s + C.topIdx + 1) % P.n)).1 ∨
          (P.sheared.vtx (C.s + C.topIdx - 1)).1 < (P.sheared.vtx (C.s + C.topIdx)).1)) ∨
      (det (P.sheared.vtx (C.s + C.topIdx - 1)) (P.sheared.vtx (C.s + C.topIdx))
          (P.sheared.vtx ((C.s + C.topIdx + 1) % P.n)) = 0 ∧
        (P.sheared.vtx (C.s + C.topIdx)).2 < (P.sheared.vtx ((C.s + C.topIdx + 1) % P.n)).2 ∧
        (P.sheared.vtx (C.s + C.topIdx)).1 < (P.sheared.vtx ((C.s + C.topIdx + 1) % P.n)).1) ∨
      (det (P.sheared.vtx (C.s + C.topIdx - 1)) (P.sheared.vtx (C.s + C.topIdx))
          (P.sheared.vtx ((C.s + C.topIdx + 1) % P.n)) = 0 ∧
        (P.sheared.vtx ((C.s + C.topIdx + 1) % P.n)).2 < (P.sheared.vtx (C.s + C.topIdx)).2) := by
  have_hn_4
  have hT := C.topIdx_le
  rw [sideBeta_iff (by rw [hC]; exact (goodShear_epsOf hG.2).2.1) hT0, show C.vertex (C.topIdx - 1) = P.sheared.vtx (C.s + C.topIdx - 1) by
      rwd [vertex_eq, show C.s + (C.topIdx - 1) = C.s + C.topIdx - 1 by omega, hC], show C.top = P.sheared.vtx (C.s + C.topIdx) by
      show C.vertex C.topIdx = _
      rwd [vertex_eq, hC], show C.vertex (C.topIdx + 1) = P.sheared.vtx ((C.s + C.topIdx + 1) % P.n) by
      show C.P.vtx ((C.s + (C.topIdx + 1)) % C.P.n) = _
      grind]
  grind

set_option maxHeartbeats 1000000 in
/-- **The orientation bit** for a top vertex other than the first. -/
theorem bitGen_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (hW8 : 8 ≤ W)
    (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n) (hT0 : 0 < C.topIdx) (c : Config)
    (hw : WordsBounded W c) (h0 : c.nreg 180000 = C.s) (h10 : c.nreg 180010 = P.n)
    (h11 : c.nreg 180011 = 1) (h13 : c.nreg 180013 = C.topIdx) :
    runs P W bitGen c 1600 c', FrameB Bbit c c' ∧ c'.nreg 180014 ≤ 1 ∧
      (c'.nreg 180014 = 1 ↔ C.sideBeta = true) := by
  have_hn_4
  have hT := C.topIdx_le
  set T := C.topIdx with hTd
  set a := C.s with had
  -- the three indices
  obtain ⟨c₁, k₁, e₁, hk₁, q60, q61, q62, R₁⟩ : runsEq P W (block [.addN 180060 180000 180013,
      .subN 180061 180060 180011, .addN 180062 180060 180011]) c 3 c₁,
    c₁.nreg 180060 = a + T ∧ c₁.nreg 180061 = a + T - 1 ∧ c₁.nreg 180062 = a + T + 1 ∧
      FrameB (fun r => decide (180060 ≤ r ∧ r < 180063)) c c₁ := by
    exec_block
    all_goals grind
  have k10 : c₁.nreg 180010 = P.n := by grind
  set qb := (a + T + 1) % P.n with hqb
  have hqbn : qb < P.n := auto Nat.mod_lt
  obtain ⟨c₂, k₂, e₂, hk₂, q62', R₂⟩ : runs P W (.ifLtN 180062 180010 .skip (.instr (.constN 180062 0))) c₁ 3 c₂,
    c₂.nreg 180062 = qb ∧ FrameB (fun r => decide (r = 180062)) c₁ c₂ := by
    by_cases hlt : a + T + 1 < P.n
    · refine ⟨_, _, auto .ifLtN_true _ (.skip e₁.wb_right), by omega, ?_,
        FrameB.refl _ _⟩
      rw [q62, hqb, Nat.mod_eq_of_lt hlt]
    · refine ⟨_, _, auto .ifLtN_false _
        (auto Exec.constN e₁.wb_right 180062 0), le_refl _, ?_, ⟨fun r hr => ?_, fun r _ => rfl,
        rfl, rfl, rfl⟩⟩
      · simp [hqb, show a + T + 1 = P.n by omega]
      · simp only [decide_eq_false_iff_not] at hr
        simp [hr]
  have lt60 : a + T < P.n := by omega
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, b63, t63⟩ := auto testV_exec hG hW (op := 2) _ (d := 180063) _
    _ _ c₂ e₂.wb_right (show c₂.nreg 180061 = a + T - 1 by grind) (show c₂.nreg 180060 = a + T by grind) q62' _ lt60 hqbn
  obtain ⟨c₄, k₄, e₄, hk₄, F₄, b64, t64⟩ := auto testV_exec hG hW (op := 3) _ (d := 180064) _
    _ _ c₃ e₃.wb_right (show c₃.nreg 180061 = a + T - 1 by grind) (show c₃.nreg 180060 = a + T by grind) (show c₃.nreg 180062 = qb by grind)
  have p60₄ : c₄.nreg 180060 = a + T := by grind
  obtain ⟨c₅, k₅, e₅, hk₅, F₅, b65, t65⟩ := auto testV_exec hG hW (op := 0) _ (d := 180065) _
    _ _ c₄ e₄.wb_right p60₄ (show c₄.nreg 180062 = qb by grind) p60₄ lt60 hqbn lt60
  have p60₅ : c₅.nreg 180060 = a + T := by grind
  obtain ⟨c₆, k₆, e₆, hk₆, F₆, b66, t66⟩ := auto testV_exec hG hW (op := 0) _ (d := 180066) _
    _ _ c₅ e₅.wb_right (show c₅.nreg 180061 = a + T - 1 by
      grind) p60₅ p60₅ _ lt60 lt60
  have p60₆ : c₆.nreg 180060 = a + T := by grind
  obtain ⟨c₇, k₇, e₇, hk₇, F₇, b67, t67⟩ := auto testV_exec hG hW (op := 1) _ (d := 180067) _
    _ _ c₆ e₆.wb_right p60₆ (show c₆.nreg 180062 = qb by grind) p60₆ lt60 hqbn lt60
  have p60₇ : c₇.nreg 180060 = a + T := by grind
  obtain ⟨c₈, k₈, e₈, hk₈, F₈, b68, t68⟩ := auto testV_exec hG hW (op := 1) _ (d := 180068) _
    _ _ c₇ e₇.wb_right (show c₇.nreg 180062 = qb by grind) p60₇ p60₇ hqbn lt60 lt60
  -- bits in `c₈`
  have B63 : c₈.nreg 180063 = c₃.nreg 180063 := by
    grind
  have B64 : c₈.nreg 180064 = c₄.nreg 180064 := by
    grind
  have B65 : c₈.nreg 180065 = c₅.nreg 180065 := by
    grind
  have B66 : c₈.nreg 180066 = c₆.nreg 180066 := by
    grind
  have B67 : c₈.nreg 180067 = c₇.nreg 180067 := auto bt_keep F₈ ((by omega))
  obtain ⟨c₉, k₉, e₉, hk₉, F₉, b14, t14⟩ := auto logicB_exec (P := P) hW8 c₈ e₈.wb_right
  rw [B63, B64, B65, B66, B67] at t14
  refine ⟨c₉, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;; e₉, by omega, ?_, b14, ?_⟩
  · exact ((((((((frameB_mono R₁ (by grind)).trans (auto frameB_mono)).trans (frameB_mono F₃ ((by grind)))).trans
      (frameB_mono F₄ ((by grind)))).trans
      (frameB_mono F₅ ((by grind)))).trans
      (frameB_mono F₆ ((by grind)))).trans
      (frameB_mono F₇ ((by grind)))).trans
      (frameB_mono F₈ ((by grind)))).trans (auto frameB_mono)
  · simp only [SignTest] at t63 t64 t65 t66 t67 t68
    rw [t14, auto sideBeta_tests, bit_of b63 t63, bit_of b64 t64, t63, t64, t65, t66, t67, t68]
