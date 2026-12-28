module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleCuR2

/-!
# WP-M (E7-B, RAM part 17): copying the translated pieces of a slot

`cpLoop`: with a slot's list address `L` (`170230`), number of pieces `q` (`170231`) and stretch
starts `g₀`, `u₀` (`170232`, `170233`), copies its `q` piece records from `L + 1` (`170234`) to the
output pointer `170222`, translating the two edge words of each record (`trI`: `trE n u₀ g₀`),
counting the pieces in `170223`.

* `whileLtN_pot2`: the loop rule with a potential and a measure growing at most by the steps;
* `cpLoop_exec`: the records written are those of `trPcR n u₀ g₀ (rdPc m L j)`, `j < q`; the
  memory below the output pointer is unchanged; the output pointer grows by `7 q` within the steps.
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## A loop rule with a lower bound -/

variable {a b n u₀ g₀ w src dst d v0 v1 v2 v3 v4 v5 v6 L q O : ℕ} {c c' : Config}

/-- **Loop rule with a potential**, also bounding the growth of a measure `ψ` by the steps. -/
theorem whileLtN_pot2 {P : Polygon} {W : ℕ} {body : Stmt} (I : Config → Prop)
    (Φ ψ : Config → ℕ) (hI : ∀ c, I c → WordsBounded W c)
    (hbody : ∀ c, I c → c.nreg a < c.nreg b →
      ∃ c' k, Exec P W body c c' k ∧ I c' ∧ Φ c' + k + 2 ≤ Φ c ∧ ψ c' ≤ ψ c + k)
 (hc : I c) :
    ∃ c' k, Exec P W (.whileLtN a b body) c c' k ∧ I c' ∧ ¬ c'.nreg a < c'.nreg b ∧
      k ≤ Φ c + 2 ∧ ψ c' ≤ ψ c + k := by
  induction_hn

/-! ## The programs -/

/-- The translation of the word in `170236` into `170237`. -/
def trI : Stmt :=
  block [.subN 170237 170236 170232, .addN 170237 170233 170237] ;;
    .ifLtN 170237 170010 .skip (block [.subN 170237 170237 170010])

/-- Copy one word. -/
def mvW : Stmt :=
  block [.loadN 170236 170234, .storeN 170222 170236, .addN 170234 170234 170011,
    .addN 170222 170222 170011]

/-- Copy one translated word. -/
def mvT : Stmt :=
  block [.loadN 170236 170234] ;; trI ;;
    block [.storeN 170222 170237, .addN 170234 170234 170011, .addN 170222 170222 170011]

/-- Copy one piece record. -/
def cpBody : Stmt :=
  mvT ;; mvW ;; mvT ;; mvW ;; mvW ;; mvW ;; mvW ;;
    block [.addN 170235 170235 170011, .addN 170223 170223 170011]

/-- **Copy the pieces of a slot.** -/
def cpLoop : Stmt := .whileLtN 170235 170231 cpBody

/-- The registers the copy writes. -/
def Bcp (r : ℕ) : Bool := decide (r = 170222 ∨ r = 170223 ∨ (170234 ≤ r ∧ r < 170238))

/-- The registers one word copy writes. -/
def Bmv (r : ℕ) : Bool := decide (r = 170222 ∨ r = 170234 ∨ r = 170236 ∨ r = 170237)

attribute [grind =] Bcp Bmv

theorem wrM_mvW : BuildRam.wrM Bmv mvW = true := by decide

theorem frameM_mono {B B' : ℕ → Bool} (h : BuildRam.FrameM B c c')
    (hB : ∀ r, B r = true → B' r = true) : BuildRam.FrameM B' c c' := by
  grind

theorem bmv_bcp (r : ℕ) (h : Bmv r = true) : Bcp r = true := by
  grind

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ}

theorem trI_exec (c : Config) (hw : WordsBounded W c)
    (h10 : c.nreg 170010 = n) (h32 : c.nreg 170232 = g₀) (h33 : c.nreg 170233 = u₀)
    (h36 : c.nreg 170236 = w) (hW : u₀ + (w - g₀) ≤ W) :
    ∃ c' k, Exec P W trI c c' k ∧ 3 ≤ k ∧ k ≤ 5 ∧ c'.nreg 170237 = trE n u₀ g₀ w ∧
      c'.nmem = c.nmem ∧ BuildRam.FrameM (fun r => decide (r = 170237)) c c' := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.subN 170237 170236 170232, .addN 170237 170233 170237]) c 2 c₁,
    c₁.nreg 170237 = u₀ + (w - g₀) ∧ c₁.nreg 170010 = n ∧ c₁.nmem = c.nmem := by
    exec_block
    all_goals grind
  have w₁ := e₁.wb_right
  have F₁ := BuildRam.exec_frameM e₁ (by decide : BuildRam.wrM (fun r => decide (r = 170237))
    (block [.subN 170237 170236 170232, .addN 170237 170233 170237]) = true)
  by_cases hlt : c₁.nreg 170237 < c₁.nreg 170010
  · have ex : Exec P W trI c c₁ (k₁ + (0 + 1)) := e₁ ;; .ifLtN_true hlt (.skip w₁)
    grind
  · obtain ⟨c₂, k₂, e₂, hk₂⟩ : runsEq P W (block [.subN 170237 170237 170010]) c₁ 1 c₂,
    c₂.nreg 170237 = c₁.nreg 170237 - c₁.nreg 170010 ∧
        c₂.nmem = c₁.nmem := by
      exec_block
      grind
    have F₂ := BuildRam.exec_frameM e₂ (by decide : BuildRam.wrM (fun r => decide (r = 170237))
      (block [.subN 170237 170237 170010]) = true)
    have ex : Exec P W trI c c₂ (k₁ + (k₂ + 2)) := e₁ ;; .ifLtN_false hlt e₂
    grind

theorem mvW_exec (c : Config) (hw : WordsBounded W c)
    (h11 : c.nreg 170011 = 1) (h34 : c.nreg 170234 = src) (h22 : c.nreg 170222 = dst)
    (hs : src + 1 ≤ W) (hd : dst + 1 ≤ W) :
    runsEq P W mvW c 4 c', c'.nreg 170234 = src + 1 ∧
      c'.nreg 170222 = dst + 1 ∧ c'.nmem = upd c.nmem dst (c.nmem src) ∧
      BuildRam.FrameM Bmv c c' := by
  suffices h : ∃ c' k, Exec P W mvW c c' k ∧ k = 4 ∧ c'.nreg 170234 = src + 1 ∧
      c'.nreg 170222 = dst + 1 ∧ c'.nmem = upd c.nmem dst (c.nmem src) by
    obtain ⟨c', k, e, h1, h2, h3, h4⟩ := h
    exact ⟨c', k, e, h1, h2, h3, h4, BuildRam.exec_frameM e wrM_mvW⟩
  exec_block
  all_goals grind

theorem mvT_exec (c : Config) (hw : WordsBounded W c)
    (h10 : c.nreg 170010 = n) (h11 : c.nreg 170011 = 1) (h32 : c.nreg 170232 = g₀)
    (h33 : c.nreg 170233 = u₀) (h34 : c.nreg 170234 = src) (h22 : c.nreg 170222 = dst)
    (hs : src + 1 ≤ W) (hd : dst + 1 ≤ W) (ht : u₀ + (c.nmem src - g₀) ≤ W) :
    ∃ c' k, Exec P W mvT c c' k ∧ 7 ≤ k ∧ k ≤ 9 ∧ c'.nreg 170234 = src + 1 ∧
      c'.nreg 170222 = dst + 1 ∧ c'.nmem = upd c.nmem dst (trE n u₀ g₀ (c.nmem src)) ∧
      BuildRam.FrameM Bmv c c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, a36, ar, am⟩ : runsEq P W (block [.loadN 170236 170234]) c 1 c₁,
    c₁.nreg 170236 = c.nmem src ∧ keeps c₁ c [170236] ∧
      c₁.nmem = c.nmem := by
    exec_block
    grind
  have F₁ := BuildRam.exec_frameM e₁ (by decide : BuildRam.wrM Bmv
    (block [.loadN 170236 170234]) = true)
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto trI_exec (P := P) c₁ e₁.wb_right
    ((ar _ (by decide)).trans h10) _
    _ a36 ht
  have f₂ : keeps c₂ c₁ [170237] := by grind
  have w₂ := e₂.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, d34, d22, dm⟩ : runsEq P W (block [.storeN 170222 170237, .addN 170234 170234 170011, .addN 170222 170222 170011]) c₂ 3 c₃,
    c₃.nreg 170234 = src + 1 ∧ c₃.nreg 170222 = dst + 1 ∧
      c₃.nmem = upd c₂.nmem dst (trE n u₀ g₀ (c.nmem src)) := by
    exec_block
    all_goals grind
  have F₃ := BuildRam.exec_frameM e₃ (by decide : BuildRam.wrM Bmv
    (block [.storeN 170222 170237, .addN 170234 170234 170011,
      .addN 170222 170222 170011]) = true)
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, by omega, d34, d22, by grind⟩

/-- Seven consecutive updates, away from them. -/
theorem upd7_lo {m : ℕ → ℕ} (h : a < d) :
    upd (upd (upd (upd (upd (upd (upd m d v0) (d + 1) v1) (d + 2) v2) (d + 3) v3) (d + 4) v4)
      (d + 5) v5) (d + 6) v6 a = m a := by
  grind

/-- Seven consecutive updates, at them. -/
theorem upd7_at {m : ℕ → ℕ} {d v0 v1 v2 v3 v4 v5 v6 : ℕ} :
    let M := upd (upd (upd (upd (upd (upd (upd m d v0) (d + 1) v1) (d + 2) v2) (d + 3) v3)
      (d + 4) v4) (d + 5) v5) (d + 6) v6
    M d = v0 ∧ M (d + 1) = v1 ∧ M (d + 2) = v2 ∧ M (d + 3) = v3 ∧ M (d + 4) = v4 ∧
      M (d + 5) = v5 ∧ M (d + 6) = v6 := by
  intro M
  refine_script_4
  · simp only [M]
    rwd [upd_other, upd_other, upd_other,
      upd_other, upd_other, upd_other, upd_same]
  · simp only [M]
    rwd [upd_other, upd_other, upd_other,
      upd_other, upd_other, upd_same]
  all_goals grind

/-- **One piece record copied.** -/
theorem cpBody_exec (c : Config) (hw : WordsBounded W c)
    (h10 : c.nreg 170010 = n) (h11 : c.nreg 170011 = 1) (h32 : c.nreg 170232 = g₀)
    (h33 : c.nreg 170233 = u₀) (h34 : c.nreg 170234 = src) (h22 : c.nreg 170222 = dst)
    (hsd : src + 7 ≤ dst) (hdW : dst + 7 ≤ W)
    (ht0 : u₀ + (c.nmem src - g₀) ≤ W) (ht2 : u₀ + (c.nmem (src + 2) - g₀) ≤ W)
    (h35 : c.nreg 170235 + 1 ≤ W) (h23 : c.nreg 170223 + 1 ≤ W) :
    ∃ c' k, Exec P W cpBody c c' k ∧ 36 ≤ k ∧ k ≤ 40 ∧
      c'.nreg 170234 = src + 7 ∧ c'.nreg 170222 = dst + 7 ∧
      c'.nreg 170235 = c.nreg 170235 + 1 ∧ c'.nreg 170223 = c.nreg 170223 + 1 ∧
      sameBelow dst c'.nmem c.nmem ∧
      c'.nmem dst = trE n u₀ g₀ (c.nmem src) ∧ c'.nmem (dst + 1) = c.nmem (src + 1) ∧
      c'.nmem (dst + 2) = trE n u₀ g₀ (c.nmem (src + 2)) ∧
      c'.nmem (dst + 3) = c.nmem (src + 3) ∧ c'.nmem (dst + 4) = c.nmem (src + 4) ∧
      c'.nmem (dst + 5) = c.nmem (src + 5) ∧ c'.nmem (dst + 6) = c.nmem (src + 6) ∧
      BuildRam.FrameM Bcp c c' := by
  -- the registers the steps keep
  have keep : ∀ {d d' : Config}, BuildRam.FrameM Bmv d d' →
      d'.nreg 170010 = d.nreg 170010 ∧ d'.nreg 170011 = d.nreg 170011 ∧
      d'.nreg 170232 = d.nreg 170232 ∧ d'.nreg 170233 = d.nreg 170233 ∧
      d'.nreg 170235 = d.nreg 170235 ∧ d'.nreg 170223 = d.nreg 170223 := by grind
  obtain ⟨c₁, k₁, e₁, hk₁, hk₁', a34, a22, am, F₁⟩ := auto mvT_exec (P := P) c
  obtain ⟨q10, q11, q32, q33, q35, q23⟩ := keep F₁
  obtain ⟨c₂, k₂, e₂, hk₂, b34, b22, bm, F₂⟩ := auto mvW_exec (P := P) c₁ e₁.wb_right
  obtain ⟨p10, p11, p32, p33, p35, p23⟩ := keep F₂
  have m2 : c₂.nmem (src + 2) = c.nmem (src + 2) := by
    rwd [bm, upd_other, am, upd_other]
  obtain ⟨c₃, k₃, e₃, hk₃, hk₃', d34, d22, dm, F₃⟩ := auto mvT_exec (P := P) c₂ e₂.wb_right
    (by rw [p10, q10, h10]) _ (by rw [p32, q32, h32]) (by rw [p33, q33, h33])
    b34 b22 _ _ (by rwa [m2])
  obtain ⟨s10, s11, s32, s33, s35, s23⟩ := keep F₃
  have m3 : c₃.nmem (src + 3) = c.nmem (src + 3) := by
    rwd [dm, upd_other, bm, upd_other, am,
      upd_other]
  obtain ⟨c₄, k₄, e₄, hk₄, f34, f22, fm, F₄⟩ := auto mvW_exec (P := P) c₃ e₃.wb_right
    (by rw [s11, p11, q11, h11])
  obtain ⟨t10, t11, t32, t33, t35, t23⟩ := keep F₄
  have m4 : c₄.nmem (src + 4) = c.nmem (src + 4) := by
    rwd [fm, upd_other, dm, upd_other, bm,
      upd_other, am, upd_other]
  obtain ⟨c₅, k₅, e₅, hk₅, g34, g22, gm, F₅⟩ := auto mvW_exec (P := P) c₄ e₄.wb_right
    (by rw [t11, s11, p11, q11, h11])
  obtain ⟨u10, u11, u32, u33, u35, u23⟩ := keep F₅
  have m5 : c₅.nmem (src + 5) = c.nmem (src + 5) := by
    rwd [gm, upd_other, fm, upd_other, dm,
      upd_other, bm, upd_other, am, upd_other]
  obtain ⟨c₆, k₆, e₆, hk₆, i34, i22, im, F₆⟩ := auto mvW_exec (P := P) c₅ e₅.wb_right
    (by rw [u11, t11, s11, p11, q11, h11])
  obtain ⟨v10, v11, v32, v33, v35, v23⟩ := keep F₆
  have m6 : c₆.nmem (src + 6) = c.nmem (src + 6) := by
    rw [im, auto upd_other, gm, auto upd_other, fm,
      auto upd_other, dm, auto upd_other, bm, auto upd_other,
      am, auto upd_other]
  obtain ⟨c₇, k₇, e₇, hk₇, j34, j22, jm, F₇⟩ := auto mvW_exec (P := P) c₆ e₆.wb_right
    (by rw [v11, u11, t11, s11, p11, q11, h11])
  obtain ⟨w10, w11, w32, w33, w35, w23⟩ := keep F₇
  have r35 : c₇.nreg 170235 = c.nreg 170235 := by rw [w35, v35, u35, t35, s35, p35, q35]
  have r23 : c₇.nreg 170223 = c.nreg 170223 := by rw [w23, v23, u23, t23, s23, p23, q23]
  have r11 : c₇.nreg 170011 = 1 := by rw [w11, v11, u11, t11, s11, p11, q11, h11]
  have w₇ := e₇.wb_right
  obtain ⟨c₈, k₈, e₈, hk₈, l35, l23, lr, lm⟩ : runsEq P W (block [.addN 170235 170235 170011, .addN 170223 170223 170011]) c₇ 2 c₈,
    c₈.nreg 170235 = c.nreg 170235 + 1 ∧ c₈.nreg 170223 = c.nreg 170223 + 1 ∧
      keeps c₈ c₇ [170235, 170223] ∧ c₈.nmem = c₇.nmem := by
    exec_block
    · omega
    · config_simp; omega
    refine ⟨rfl, ?_, ?_, fun r h1 h2 => ?_, rfl⟩
    · config_simp; rw [r35, r11]
    · config_simp; rw [r23, r11]
    · simp [upd, h1, h2]
  have mem : ∀ a, c₈.nmem a = upd (upd (upd (upd (upd (upd (upd c.nmem dst
      (trE n u₀ g₀ (c.nmem src))) (dst + 1) (c.nmem (src + 1)))
      (dst + 2) (trE n u₀ g₀ (c.nmem (src + 2)))) (dst + 3) (c.nmem (src + 3)))
      (dst + 4) (c.nmem (src + 4))) (dst + 5) (c.nmem (src + 5))) (dst + 6) (c.nmem (src + 6)) a := by
    intro a
    rw [lm, jm, ← m6, im, ← m5, gm, ← m4, fm, ← m3, dm, ← m2, bm, ← show c₁.nmem (src + 1) = c.nmem (src + 1) by rwd [am, upd_other], am]
  refine ⟨c₈, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈, by omega, by omega, by rwa [auto lr],
    by rwa [auto lr], l35, l23, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, (frameM_mono (F₁.trans (F₂.trans (F₃.trans (F₄.trans (F₅.trans (F₆.trans F₇))))))
      bmv_bcp).trans (BuildRam.exec_frameM e₈ (by decide : BuildRam.wrM Bcp
      (block [.addN 170235 170235 170011, .addN 170223 170223 170011]) = true))⟩
  · rw [mem]; exact upd7_lo ha
  all_goals (rw [mem])
  all_goals first
    | exact upd7_at.1 | exact upd7_at.2.1 | exact upd7_at.2.2.1 | exact upd7_at.2.2.2.1
    | exact upd7_at.2.2.2.2.1 | exact upd7_at.2.2.2.2.2.1 | exact upd7_at.2.2.2.2.2.2

/-- **The pieces of a slot copied**, translated. -/
theorem cpLoop_exec (c : Config) (hw : WordsBounded W c)
    (h10 : c.nreg 170010 = n) (h11 : c.nreg 170011 = 1) (h31 : c.nreg 170231 = q)
    (h32 : c.nreg 170232 = g₀) (h33 : c.nreg 170233 = u₀) (h34 : c.nreg 170234 = L + 1)
    (h35 : c.nreg 170235 = 0)
    (hLO : L + 1 + 7 * q ≤ O) (hOd : O < c.nreg 170222) (hdW : c.nreg 170222 + 7 * q ≤ W)
    (hcnt : c.nreg 170223 + q ≤ W) (hu : u₀ < n) (hnW : 2 * n ≤ W)
    (hed : ∀ i, i < q → c.nmem (L + 1 + 7 * i) - g₀ < n ∧ c.nmem (L + 1 + 7 * i + 2) - g₀ < n) :
    ∃ c' k, Exec P W cpLoop c c' k ∧ k ≤ 42 * q + 2 ∧ 7 * q ≤ k ∧
      c'.nreg 170222 = c.nreg 170222 + 7 * q ∧ c'.nreg 170223 = c.nreg 170223 + q ∧
      sameBelow (c.nreg 170222) c'.nmem c.nmem ∧
      (∀ j, j < q → ∀ f, f < 7 →
        c'.nmem (c.nreg 170222 + 7 * j + f) = pcW (trPcR n u₀ g₀ (rdPc c.nmem L j)) f) ∧
      BuildRam.FrameM Bcp c c' := by
  set d₀ := c.nreg 170222 with hd₀
  set n₀ := c.nreg 170223 with hn₀
  set m₀ := c.nmem with hm₀
  let I : Config → Prop := fun d => WordsBounded W d ∧ ∃ i, i ≤ q ∧ d.nreg 170235 = i ∧
    d.nreg 170234 = L + 1 + 7 * i ∧ d.nreg 170222 = d₀ + 7 * i ∧ d.nreg 170223 = n₀ + i ∧
    sameBelow d₀ d.nmem m₀ ∧
    (∀ j, j < i → ∀ f, f < 7 → d.nmem (d₀ + 7 * j + f) = pcW (trPcR n u₀ g₀ (rdPc m₀ L j)) f) ∧
    BuildRam.FrameM Bcp c d
  obtain ⟨c', k, e, ⟨w', i, hiq, r35, r34⟩, hex, hk⟩ :=
    whileLtN_pot2 (P := P) (a := 170235) (b := 170231) (body := cpBody) I
      (fun d => 42 * (q - d.nreg 170235)) (fun d => d.nreg 170222) (fun _ h => h.1)
      (fun d ⟨wd, i, hiq, d35, d34, d22, d23, dlo, dout, dF⟩ hlt => by
        have d31 : d.nreg 170231 = q := by grind
        rw [d35, d31] at hlt
        have dsrc : ∀ f, f < 7 → d.nmem (L + 1 + 7 * i + f) = m₀ (L + 1 + 7 * i + f) :=
          by grind
        obtain ⟨he0⟩ := hed i hlt
        obtain ⟨d', k', e', hk', hk'', a34, a22, a35, a23, alo, a0, a1, a2, a3, a4, a5, a6, aF⟩ :=
          auto cpBody_exec (P := P) d wd ((dF.1 _ (by decide)).trans h10)
            _ ((dF.1 _ (by decide)).trans h32)
            ((dF.1 _ (by decide)).trans h33)
        refine ⟨d', k', e', ⟨e'.wb_right, i + 1, by omega, by omega,
          by omega, by omega, by omega,
          by grind, fun j hj f hf => ?_, dF.trans aF⟩,
          by grind⟩
        rcases (show j < i ∨ j = i by omega) with hj' | rfl
        · grind
        · interval_cases f
          · grind [pcW, trPcR, rdPc]
          all_goals grind [pcW, trPcR, rdPc])
      (c := c) ⟨hw, 0, by omega, h35, by omega, by omega, by omega, by grind,
        by omega, BuildRam.FrameM.refl _ _⟩
  have r31 : c'.nreg 170231 = q := by grind
  rw [r35, r31] at hex
  subst (by omega)
  refine (by grind [cpLoop])
