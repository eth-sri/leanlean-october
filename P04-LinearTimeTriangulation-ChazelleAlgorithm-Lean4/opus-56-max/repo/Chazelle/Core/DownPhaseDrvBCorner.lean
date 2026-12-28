module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvBSig
public import Chazelle.Core.DownPhaseDrvBGeo

/-!
# Down-phase base (D9), RAM: the corner test at a host point

For the corner `a → v → b` of three host points held in the register triples `212060`, `212063`,
`212066`, `cornerS` runs nine sign tests (heights and abscissae of the neighbours against `v`, one
orientation) and decides `emitG a v b σ` for both directions: the bit `212084` for `σ = 1`
(direction code `0`), the bit `212085` for `σ = -1` (code `1`).

* `emD`: the decision on the nine bits; `emD_iff`: it is `emitG`;
* **`cornerS_exec`**: at most `2300` steps; writes the kernel registers and `212071 … 212085`.

Constants: `212000 = 1`, `212001 = 0`.
-/

namespace Chazelle.Core.DrvB

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

/-! ## The decision on the bits -/

variable {A1 A2 B1 B2 D X1 X2 X3 X4 : Bool} {d n : ℕ} {sa sv sb : SymPt}

/-- **The corner decision on the nine bits**, for the direction codes `0` and `1`:
`A1 = [a.y < v.y]`, `A2 = [v.y < a.y]`, `B1 = [b.y < v.y]`, `B2 = [v.y < b.y]`, `D = [0 < det a v b]`,
`X1 = [v.x < a.x]`, `X2 = [a.x < v.x]`, `X3 = [b.x < v.x]`, `X4 = [v.x < b.x]`. -/
def emD (A1 A2 B1 B2 D X1 X2 X3 X4 : Bool) : Bool × Bool :=
  if !A1 && !A2 then
    (if !B1 && !B2 then (false, false) else if B2 then (false, X1) else (X2, false))
  else if !B1 && !B2 then
    (if A2 then (X3, false) else (false, X4))
  else if A2 == B2 then (!D, !D) else (B1, !B1)

/-- **The bit decision is the corner decision.** -/
theorem emD_iff {a v b : Point}
    (hA1 : A1 = true ↔ a.2 < v.2) (hA2 : A2 = true ↔ v.2 < a.2)
    (hB1 : B1 = true ↔ b.2 < v.2) (hB2 : B2 = true ↔ v.2 < b.2)
    (hD : D = true ↔ 0 < det a v b) (hX1 : X1 = true ↔ v.1 < a.1) (hX2 : X2 = true ↔ a.1 < v.1)
    (hX3 : X3 = true ↔ b.1 < v.1) (hX4 : X4 = true ↔ v.1 < b.1) :
    ((emD A1 A2 B1 B2 D X1 X2 X3 X4).1 = true ↔ emitG a v b 1) ∧
      ((emD A1 A2 B1 B2 D X1 X2 X3 X4).2 = true ↔ emitG a v b (-1)) := by
  have e1 : A1 = decide (a.2 < v.2) := by grind
  have e2 : A2 = decide (v.2 < a.2) := by grind
  have e3 : B1 = decide (b.2 < v.2) := by grind
  have e4 : B2 = decide (v.2 < b.2) := by grind
  have e5 : D = decide (0 < det a v b) := by grind
  have e6 : X1 = decide (v.1 < a.1) := by grind
  have e7 : X2 = decide (a.1 < v.1) := auto Bool.eq_iff_iff.2
  have e8 : X3 = decide (b.1 < v.1) := auto Bool.eq_iff_iff.2
  have e9 : X4 = decide (v.1 < b.1) := by grind
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9
  unfold emD emitG Brute.emitR
  rcases lt_trichotomy a.2 v.2 with ha | ha | ha <;>
    rcases lt_trichotomy b.2 v.2 with hb | hb | hb
  · grind
  · grind
  · grind
  all_goals grind

/-! ## The program -/

/-- The nine tests. -/
def testsS : Stmt :=
  tstR 1 212060 212063 212063 212071 ;; tstR 1 212063 212060 212063 212072 ;;
    tstR 1 212066 212063 212063 212073 ;; tstR 1 212063 212066 212063 212074 ;;
      tstR 2 212060 212063 212066 212075 ;; tstR 0 212063 212060 212063 212076 ;;
        tstR 0 212060 212063 212063 212077 ;; tstR 0 212066 212063 212063 212078 ;;
          tstR 0 212063 212066 212063 212079

/-- Set the two answers to constants. -/
def setE (v0 v1 : ℕ) : Stmt := block [.constN 212084 v0, .constN 212085 v1]

/-- **The decision tree** on the bits `212071 … 212079` (`emD`). -/
def decideS : Stmt :=
  block [.addN 212082 212071 212072, .addN 212083 212073 212074] ;;
    .ifLtN 212001 212082
      -- `a` not at the height of `v`
      (.ifLtN 212001 212083
        (.ifLtN 212072 212074 (block [.copyN 212084 212073, .subN 212085 212000 212073])
          (.ifLtN 212074 212072 (block [.copyN 212084 212073, .subN 212085 212000 212073])
            (block [.subN 212084 212000 212075, .subN 212085 212000 212075])))
        (.ifLtN 212001 212072 (block [.copyN 212084 212078, .constN 212085 0])
          (block [.constN 212084 0, .copyN 212085 212079])))
      -- `a` at the height of `v`
      (.ifLtN 212001 212083
        (.ifLtN 212001 212074 (block [.constN 212084 0, .copyN 212085 212076])
          (block [.copyN 212084 212077, .constN 212085 0]))
        (setE 0 0))

/-- **The corner test.** -/
def cornerS : Stmt := testsS ;; decideS

/-- The registers `cornerS` writes. -/
def Bcor (r : ℕ) : Bool := Bk r || decide (212071 ≤ r ∧ r ≤ 212085)

attribute [grind =] Bcor

section exec

variable {P : Polygon} {W : ℕ}

theorem bt_cor (hd : 212071 ≤ d ∧ d ≤ 212085) (r : ℕ) (h : Brute.Bt d r = true) :
    Bcor r = true := by
  grind

theorem wr_decideS : wr (fun r => decide (212082 ≤ r ∧ r ≤ 212085)) decideS = true := by decide

set_option maxHeartbeats 4000000 in
/-- **The nine tests.** -/
theorem testsS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config) (hw : WordsBounded W c)
 (ia : c.SymPtIn 212060 sa) (iv : c.SymPtIn 212063 sv)
    (ib : c.SymPtIn 212066 sb) (la : sa.Lt P.n) (lv : sv.Lt P.n) (lb : sb.Lt P.n) :
    runs P W testsS c (9 * 245) c', FrameB Bcor c c' ∧
      (∀ r, 212071 ≤ r → r ≤ 212079 → c'.nreg r ≤ 1) ∧
      (c'.nreg 212071 = 1 ↔ (sa.eval P.sheared).2 < (sv.eval P.sheared).2) ∧
      (c'.nreg 212072 = 1 ↔ (sv.eval P.sheared).2 < (sa.eval P.sheared).2) ∧
      (c'.nreg 212073 = 1 ↔ (sb.eval P.sheared).2 < (sv.eval P.sheared).2) ∧
      (c'.nreg 212074 = 1 ↔ (sv.eval P.sheared).2 < (sb.eval P.sheared).2) ∧
      (c'.nreg 212075 = 1 ↔ 0 < det (sa.eval P.sheared) (sv.eval P.sheared) (sb.eval P.sheared)) ∧
      (c'.nreg 212076 = 1 ↔ (sv.eval P.sheared).1 < (sa.eval P.sheared).1) ∧
      (c'.nreg 212077 = 1 ↔ (sa.eval P.sheared).1 < (sv.eval P.sheared).1) ∧
      (c'.nreg 212078 = 1 ↔ (sb.eval P.sheared).1 < (sv.eval P.sheared).1) ∧
      (c'.nreg 212079 = 1 ↔ (sv.eval P.sheared).1 < (sb.eval P.sheared).1) := by
  have oa : OutK 212060 := by grind
  have ov : OutK 212063 := by grind
  have ob : OutK 212066 := by grind
  -- a test keeps the three triples and the earlier bits
  have keep : ∀ {d : ℕ} {c₁ c₂ : Config}, 212071 ≤ d → d ≤ 212079 → FrameB (Brute.Bt d) c₁ c₂ →
      agreesOn r c₂ c₁, (r < 10000 ∨ 10500 ≤ r) → r ≠ d := by
    grind
  have tr : ∀ {c₁ c₂ : Config} {x : ℕ} {s : SymPt}, c₁.SymPtIn x s → x = 212060 ∨ x = 212063 ∨
      x = 212066 → (agreesOn r c₂ c₁, 212060 ≤ r → r < 212069) → c₂.SymPtIn x s := by
    intro c₁ c₂ x s h hx hr
    exact auto symPtIn_of_eq
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, b₁, t₁⟩ := auto tstR_exec hG hW (op := 1) _
    (d := 212071) oa ov ov c
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, b₂, t₂⟩ := auto tstR_exec hG hW (op := 1) _
    (d := 212072) ov oa ov c₁ e₁.wb_right _ _
    _ lv la lv
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, b₃, t₃⟩ := auto tstR_exec hG hW (op := 1) _
    (d := 212073) ob ov ov c₂ e₂.wb_right _ _
    _ lb lv lv
  have g₃ := keep (by norm_num) (by norm_num) f₃
  have tr₃ : ∀ {x : ℕ} {s : SymPt}, c.SymPtIn x s → x = 212060 ∨ x = 212063 ∨ x = 212066 →
      c₃.SymPtIn x s := fun h hx => auto tr ((show ∀ {x : ℕ} {s : SymPt}, c.SymPtIn x s → x = 212060 ∨ x = 212063 ∨ x = 212066 →
      c₂.SymPtIn x s by grind) h hx)
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, b₄, t₄⟩ := auto tstR_exec hG hW (op := 1) _
    (d := 212074) ov ob ov c₃ e₃.wb_right _ _
    _ lv lb lv
  have g₄ := keep (by norm_num) (by norm_num) f₄
  have tr₄ : ∀ {x : ℕ} {s : SymPt}, c.SymPtIn x s → x = 212060 ∨ x = 212063 ∨ x = 212066 →
      c₄.SymPtIn x s := fun h hx => auto tr (tr₃ h hx)
  obtain ⟨c₅, k₅, e₅, hk₅, f₅, b₅, t₅⟩ := auto tstR_exec hG hW (op := 2) _
    (d := 212075) oa ov ob c₄ e₄.wb_right _ _
    _ la lv lb
  have g₅ := keep (by norm_num) (by norm_num) f₅
  have tr₅ : ∀ {x : ℕ} {s : SymPt}, c.SymPtIn x s → x = 212060 ∨ x = 212063 ∨ x = 212066 →
      c₅.SymPtIn x s := fun h hx => auto tr (tr₄ h hx)
  obtain ⟨c₆, k₆, e₆, hk₆, f₆, b₆, t₆⟩ := auto tstR_exec hG hW (op := 0) _
    (d := 212076) ov oa ov c₅ e₅.wb_right _ _
    _ lv la lv
  have g₆ := keep (by norm_num) (by norm_num) f₆
  have tr₆ : ∀ {x : ℕ} {s : SymPt}, c.SymPtIn x s → x = 212060 ∨ x = 212063 ∨ x = 212066 →
      c₆.SymPtIn x s := fun h hx => auto tr (tr₅ h hx)
  obtain ⟨c₇, k₇, e₇, hk₇, f₇, b₇, t₇⟩ := auto tstR_exec hG hW (op := 0) _
    (d := 212077) oa ov ov c₆ e₆.wb_right _ _
    _ la lv lv
  have g₇ := keep (by norm_num) (by norm_num) f₇
  have tr₇ : ∀ {x : ℕ} {s : SymPt}, c.SymPtIn x s → x = 212060 ∨ x = 212063 ∨ x = 212066 →
      c₇.SymPtIn x s := fun h hx => auto tr (tr₆ h hx)
  obtain ⟨c₈, k₈, e₈, hk₈, f₈, b₈, t₈⟩ := auto tstR_exec hG hW (op := 0) _
    (d := 212078) ob ov ov c₇ e₇.wb_right _ _
    _ lb lv lv
  have g₈ := keep (by norm_num) (by norm_num) f₈
  have tr₈ : ∀ {x : ℕ} {s : SymPt}, c.SymPtIn x s → x = 212060 ∨ x = 212063 ∨ x = 212066 →
      c₈.SymPtIn x s := fun h hx => auto tr (tr₇ h hx)
  obtain ⟨c₉, k₉, e₉, hk₉, f₉, b₉, t₉⟩ := auto tstR_exec hG hW (op := 0) _
    (d := 212079) ov ob ov c₈ e₈.wb_right _ _
    _ lv lb lv
  have g₉ := keep (by norm_num) (by norm_num) f₉
  -- the bits survive the later tests
  have v1 : c₉.nreg 212071 = c₁.nreg 212071 := by
    rwd [g₉, g₈,
      g₇, g₆,
      g₅, g₄,
      g₃, (keep (by norm_num) (by norm_num) f₂) _ (by norm_num) (by norm_num)]
  have v2 : c₉.nreg 212072 = c₂.nreg 212072 := by
    rwd [g₉, g₈,
      g₇, g₆,
      g₅, g₄,
      g₃]
  have v3 : c₉.nreg 212073 = c₃.nreg 212073 := by
    rwd [g₉, g₈,
      g₇, g₆,
      g₅, g₄]
  have v4 : c₉.nreg 212074 = c₄.nreg 212074 := by
    rwd [g₉, g₈,
      g₇, g₆,
      g₅]
  have v5 : c₉.nreg 212075 = c₅.nreg 212075 := by
    rwd [g₉, g₈,
      g₇, g₆]
  have v6 : c₉.nreg 212076 = c₆.nreg 212076 := by
    rwd [g₉, g₈,
      g₇]
  have v7 : c₉.nreg 212077 = c₇.nreg 212077 := by
    rwd [g₉, g₈]
  have v8 : c₉.nreg 212078 = c₈.nreg 212078 := by
    grind
  refine ⟨c₉, k₁ + (k₂ + (k₃ + (k₄ + (k₅ + (k₆ + (k₇ + (k₈ + k₉))))))),
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;; e₉,
    by omega, by
      have hh : ∀ {d : ℕ} {c₁ c₂ : Config}, 212071 ≤ d ∧ d ≤ 212085 → FrameB (Brute.Bt d) c₁ c₂ →
          FrameB Bcor c₁ c₂ := fun hd f => fbMono f (bt_cor hd)
      exact fbTrans (fbTrans (fbTrans (fbTrans (fbTrans (fbTrans (fbTrans (fbTrans
        (auto hh _ f₁) (auto hh _ f₂)) (auto hh _ f₃)) (auto hh _ f₄))
        (auto hh _ f₅)) (auto hh _ f₆)) (auto hh _ f₇)) (auto hh _ f₈))
        (auto hh _ f₉), ?_, by rwa [v1], by rwa [v2], by rwa [v3],
    by rwa [v4], by rwa [v5], by rwa [v6], by rwa [v7],
    by rwa [v8], t₉⟩
  intro r h1 h2
  interval_cases r
  · omega
  · omega
  · omega
  all_goals omega

/-- The value of a bit. -/
def bv (b : Bool) : ℕ := if b then 1 else 0

/-- A test bit as a Boolean. -/
theorem bv_of_bit (h : n ≤ 1) : n = bv (decide (n = 1)) := by
  grind [bv]

set_option maxHeartbeats 4000000 in
/-- **The decision tree.** -/
theorem decideS_exec (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0)
    (h1 : c.nreg 212071 = bv A1) (h2 : c.nreg 212072 = bv A2) (h3 : c.nreg 212073 = bv B1)
    (h4 : c.nreg 212074 = bv B2) (h5 : c.nreg 212075 = bv D) (h6 : c.nreg 212076 = bv X1)
    (h7 : c.nreg 212077 = bv X2) (h8 : c.nreg 212078 = bv X3) (h9 : c.nreg 212079 = bv X4) :
    runs P W decideS c 12 c', c'.nreg 212084 = bv (emD A1 A2 B1 B2 D X1 X2 X3 X4).1 ∧
      c'.nreg 212085 = bv (emD A1 A2 B1 B2 D X1 X2 X3 X4).2 ∧
      FrameB (fun r => decide (212082 ≤ r ∧ r ≤ 212085)) c c' := by
  obtain ⟨c', k, ex, hk, q1, q2⟩ : runs P W decideS c 12 c',
    c'.nreg 212084 = bv (emD A1 A2 B1 B2 D X1 X2 X3 X4).1 ∧
      c'.nreg 212085 = bv (emD A1 A2 B1 B2 D X1 X2 X3 X4).2 := by
    refine spec_seq ?_
    exec_block
    · grind [bv]
    · grind [bv]
    · cases A1 <;> cases A2 <;> cases B1 <;> cases B2 <;>
        simp only [bv, ite_true, ite_false, Bool.false_eq_true] at h1 h2 h3 h4 ⊢ <;>
        (repeat (first
          | refine spec_ifLtN_true (by config_simp; simp only [h1, h2, h3, h4, c1]; omega) ?_
          | refine spec_ifLtN_false (by config_simp; simp only [h1, h2, h3, h4, c1]; omega) ?_)) <;>
        (try unfold setE) <;> exec_block <;> (try omega) <;>
        refine ⟨by omega, ?_, ?_⟩ <;> config_simp <;>
        (try simp only [c0, h5, h6, h7, h8, h9]) <;>
        cases D <;> cases X1 <;> cases X2 <;> cases X3 <;> cases X4 <;> simp [emD, bv, h3]
  exact ⟨c', k, ex, hk, q1, q2, exec_frameB ex wr_decideS⟩

theorem bcor_dec (r : ℕ) (h : decide (212082 ≤ r ∧ r ≤ 212085) = true) : Bcor r = true := by
  grind

/-- **The corner test** (at most `2300` steps). -/
theorem cornerS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config) (hw : WordsBounded W c)
 (ia : c.SymPtIn 212060 sa) (iv : c.SymPtIn 212063 sv)
    (ib : c.SymPtIn 212066 sb) (la : sa.Lt P.n) (lv : sv.Lt P.n) (lb : sb.Lt P.n)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0) :
    runs P W cornerS c 2300 c', FrameB Bcor c c' ∧
      c'.nreg 212084 ≤ 1 ∧ c'.nreg 212085 ≤ 1 ∧
      (c'.nreg 212084 = 1 ↔ emitG (sa.eval P.sheared) (sv.eval P.sheared) (sb.eval P.sheared) 1) ∧
      (c'.nreg 212085 = 1 ↔ emitG (sa.eval P.sheared) (sv.eval P.sheared) (sb.eval P.sheared) (-1)) := by
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, hb⟩ :=
    auto testsS_exec hG hW c
  obtain ⟨c₂, k₂, e₂, hk₂, q1, q2, f₂⟩ := auto decideS_exec (P := P) c₁ e₁.wb_right _ _ _
    (auto bv_of_bit)
    (auto bv_of_bit)
    (auto bv_of_bit)
    (auto bv_of_bit)
    (auto bv_of_bit)
    (auto bv_of_bit)
    (auto bv_of_bit)
    (auto bv_of_bit)
    (auto bv_of_bit)
  obtain ⟨m1⟩ := auto emD_iff (a := sa.eval P.sheared) (v := sv.eval P.sheared) (b := sb.eval P.sheared)
    (A1 := decide (c₁.nreg 212071 = 1)) (A2 := decide (c₁.nreg 212072 = 1))
    (B1 := decide (c₁.nreg 212073 = 1)) (B2 := decide (c₁.nreg 212074 = 1))
    (D := decide (c₁.nreg 212075 = 1)) (X1 := decide (c₁.nreg 212076 = 1))
    (X2 := decide (c₁.nreg 212077 = 1)) (X3 := decide (c₁.nreg 212078 = 1))
    (X4 := decide (c₁.nreg 212079 = 1))
  refine ⟨c₂, k₁ + k₂, e₁ ;; e₂, by omega, fbTrans f₁ (fbMono f₂ bcor_dec),
    by grind [bv], by grind [bv], ?_, ?_⟩
  all_goals grind [bv]
