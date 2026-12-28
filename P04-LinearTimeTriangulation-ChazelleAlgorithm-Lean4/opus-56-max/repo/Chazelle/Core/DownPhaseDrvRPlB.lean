module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvRPlA
public import Mathlib.Data.List.GetD

/-!
# Down-phase driver (RAM side): the leaf planner, part 2 (one run item)

`plRun` writes the leaves `runLeaves n C p a ℓ` of a run item (`a = r219010`, `ℓ = r219011`,
host offset `p = r219007`): nothing if `ℓ < 3`, else one or two chunk loops (`plRun_exec`).

Extra registers: `219001` `n`, `219019 = 2`, `219026 = n - 1`, scratch `219022 … 219025`.
-/

namespace Chazelle.Core.DrvR

open Machine Machine.Stmt Programs BuildRam

@[expose] public section

variable {m m' : ℕ → ℕ} {A n C a ℓ p k ptr : ℕ} {L L₂ : List (ℕ × ℕ × ℕ)}

/-- The leaves of one host item at host offset `p`. -/
def itemLeaves (n C p : ℕ) : HostItem → List (ℕ × ℕ × ℕ)
  | .run a ℓ => runLeaves n C p a ℓ
  | .pt _ => []

theorem hostLeaves_append (n C : ℕ) : ∀ (H₁ H₂ : Host) (p : ℕ),
    hostLeaves n C p (H₁ ++ H₂) = hostLeaves n C p H₁ ++ hostLeaves n C (p + (H₁.pts n).length) H₂
  | [], H₂, p => by simp [hostLeaves, Host.pts]
  | .run a ℓ :: H₁, H₂, p => by
    simp only [List.cons_append, hostLeaves, hostLeaves_append n C H₁ H₂, List.append_assoc]
    grind [Host.pts, HostItem.pts]
  | .pt x :: H₁, H₂, p => by
    simp only [List.cons_append, hostLeaves, hostLeaves_append n C H₁ H₂]
    grind [Host.pts, HostItem.pts]

theorem hostLeaves_single (n C p : ℕ) (it : HostItem) :
    hostLeaves n C p [it] = itemLeaves n C p it := by
  cases it <;> simp [hostLeaves, itemLeaves]

/-- A chord list written in two parts. -/
theorem clAt_append
    (h₁ : ChordListAt m A L) (h₂ : ChordListAt m (A + 3 * L.length) L₂) :
    ChordListAt m A (L ++ L₂) := by
  grind [ChordListAt]

/-- A chord list survives memory changes outside its words. -/
theorem clAt_congr (h : ChordListAt m A L)
    (hm : ∀ x, A ≤ x → x < A + 3 * L.length → m' x = m x) : ChordListAt m' A L := by
  grind [ChordListAt]

/-- The wrap-around case: two chunk loops around the edge `v_{n-1} v_0`. -/
def plRunW : Stmt :=
  block [.subN 219014 219026 219022] ;;
    plCh ;;
      block [.subN 219025 219001 219022, .addN 219012 219007 219018,
          .addN 219012 219012 219025, .copyN 219013 219017, .subN 219014 219023 219025] ;;
        plCh

/-- `u = (a + 1) mod n`, `L = ℓ - 2`, `u + L`, `s = p + 1`, `a := u`. -/
def plRunPre : Stmt :=
  block [.addN 219022 219010 219018] ;;
    .ifLtN 219022 219001 .skip (.instr (.constN 219022 0)) ;;
      block [.subN 219023 219011 219019, .addN 219024 219022 219023,
        .addN 219012 219007 219018, .copyN 219013 219022]

/-- **The leaves of a run item.** -/
def plRun : Stmt :=
  .ifLtN 219011 219020 .skip
    (plRunPre ;; .ifLtN 219024 219001 (.instr (.copyN 219014 219023) ;; plCh) plRunW)

/-- The registers `plRun` writes. -/
def Brun (r : ℕ) : Bool := Bch r || decide (219022 ≤ r ∧ r ≤ 219025)

attribute [grind =] Brun

section exec

variable {P : Polygon} {W : ℕ}

/-- The common hypotheses of the planner steps: constants and the chunk size. -/
structure PlConst (n C : ℕ) (d : Config) : Prop where
  r01 : d.nreg 219001 = n
  r02 : d.nreg 219002 = C
  r17 : d.nreg 219017 = 0
  r18 : d.nreg 219018 = 1
  r19 : d.nreg 219019 = 2
  r20 : d.nreg 219020 = 3
  r26 : d.nreg 219026 = n - 1

theorem PlConst.keep {d d' : Config} (h : PlConst n C d)
    (hk : agreesOn r d' d, (r = 219001 ∨ r = 219002 ∨ (219017 ≤ r ∧ r ≤ 219020) ∨ r = 219026)) : PlConst n C d' :=
  ⟨by grind [r01], by grind [r02],
    by grind [r17], by grind [r18],
    by grind [r19], by grind [r20],
    by grind [r26]⟩

set_option maxHeartbeats 4000000 in
/-- **The leaves of a run item** are written at the pointer. -/
theorem plRun_exec (hC : 1 ≤ C) (hn : 2 ≤ n) (d : Config) (hw : WordsBounded W d)
    (hK : PlConst n C d) (h10 : d.nreg 219010 = a) (h11 : d.nreg 219011 = ℓ)
    (h07 : d.nreg 219007 = p) (h16 : d.nreg 219016 = ptr) (h04 : d.nreg 219004 = k)
    (ha : a < n) (hℓ : ℓ < n) (hWp : p + ℓ + n + 1 ≤ W)
    (hWt : ptr + 3 * (runLeaves n C p a ℓ).length ≤ W)
    (hWk : k + (runLeaves n C p a ℓ).length ≤ W) :
    runs P W plRun d (15 * (runLeaves n C p a ℓ).length + 40) d',
      d'.nreg 219016 = ptr + 3 * (runLeaves n C p a ℓ).length ∧
      d'.nreg 219004 = k + (runLeaves n C p a ℓ).length ∧
      ChordListAt d'.nmem ptr (runLeaves n C p a ℓ) ∧
      (∀ x, (x < ptr ∨ ptr + 3 * (runLeaves n C p a ℓ).length ≤ x) → d'.nmem x = d.nmem x) ∧
      FrameM Brun d d' := by
  by_cases h3 : ℓ < 3
  · rw [show runLeaves n C p a ℓ = [] by grind [runLeaves]]
    refine ⟨d, 0 + 1, .ifLtN_true (by grind [PlConst.r20]) (.skip hw), by simp,
      by omega, by omega, fun i hi => by grind, by omega, FrameM.refl _ _⟩
  -- `u = (a + 1) % n`, `L = ℓ - 2`
  have hu : (a + 1) % n = if a + 1 < n then a + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show a + 1 = n by omega, Nat.mod_self]
  set u := (a + 1) % n with hud
  have hun : u < n := by grind
  obtain ⟨d₁, j₁, e₁, hj₁⟩ : runs P W plRunPre d 8 d₁,
    d₁.nreg 219022 = u ∧ d₁.nreg 219023 = ℓ - 2 ∧ d₁.nreg 219024 = u + (ℓ - 2) ∧
      d₁.nreg 219012 = p + 1 ∧ d₁.nreg 219013 = u ∧
      (agreesOn r d₁ d, ¬ (219012 ≤ r ∧ r ≤ 219013) → ¬ (219022 ≤ r ∧ r ≤ 219024)) ∧
      d₁.nmem = d.nmem := by
    have e₁ := Exec.addN (P := P) hw 219022 219010 219018 (by grind [PlConst.r18])
    set c₁ := { d with nreg := upd d.nreg 219022 (d.nreg 219010 + d.nreg 219018) } with hc₁
    have q22 : c₁.nreg 219022 = a + 1 := by grind [PlConst.r18]
    unfold plRunPre
    obtain ⟨c₂, j₂, e₂, hj₂⟩ : runs P W (.ifLtN 219022 219001 .skip (.instr (.constN 219022 0))) c₁ 3 c₂,
      c₂.nreg 219022 = u ∧ keeps c₂ c₁ [219022] ∧ c₂.nmem = c₁.nmem := by
      by_cases hlt : a + 1 < n
      · refine ⟨c₁, 0 + 1, .ifLtN_true (by grind [PlConst.r01])
          (.skip e₁.wb_right), by omega, by grind, by omega, rfl⟩
      · refine ⟨_, 1 + 2, .ifLtN_false (by grind [PlConst.r01])
          (auto Exec.constN e₁.wb_right 219022 0), by omega, ?_,
          by grind, rfl⟩
        grind
    have w₂ := e₂.wb_right
    have b19 : c₂.nreg 219019 = 2 := by grind [PlConst.r19]
    obtain ⟨c₃, j₃, e₃, hj₃, w23, w24, w12, w13, g₃⟩ : runsEq P W (block [.subN 219023 219011 219019, .addN 219024 219022 219023,
          .addN 219012 219007 219018, .copyN 219013 219022]) c₂ 4 c₃,
      c₃.nreg 219023 = ℓ - 2 ∧ c₃.nreg 219024 = u + (ℓ - 2) ∧ c₃.nreg 219012 = p + 1 ∧
        c₃.nreg 219013 = u ∧
        (agreesOn r c₃ c₂, ¬ (219012 ≤ r ∧ r ≤ 219013) → r ≠ 219023 → r ≠ 219024) ∧
        c₃.nmem = c₂.nmem := by
      exec_block
      all_goals grind
    refine ⟨c₃, (1 + 0) + (j₂ + j₃), (e₁ ;; .skip e₁.wb_right) ;; e₂ ;; e₃, by omega, ?_,
      w23, w24, w12, w13, ?_, ?_⟩
    all_goals grind
  have w₁ := e₁.wb_right
  have kK : PlConst n C d₁ := auto hK.keep
  have_k07
  have hf₁ : FrameM Brun d d₁ := ⟨by grind,
    (exec_frameM e₁ (by decide : wrM Brun plRunPre = true)).2.1,
    (exec_frameM e₁ (by decide : wrM Brun plRunPre = true)).2.2.1,
    (exec_frameM e₁ (by decide : wrM Brun plRunPre = true)).2.2.2⟩
  by_cases hnw : u + (ℓ - 2) < n
  · -- no wrap-around: one chunk loop
    rw [show runLeaves n C p a ℓ = chunks C (p + 1) u (ℓ - 2) by
        grind [runLeaves]] at hWt hWk ⊢
    have e₂ := Exec.copyN (P := P) w₁ 219014 219023
    set d₂ := { d₁ with nreg := upd d₁.nreg 219014 (d₁.nreg 219023) } with hd₂
    have g₂ : keeps d₂ d₁ [219014] := by grind
    have kK₂ : PlConst n C d₂ := auto kK.keep
    obtain ⟨d', j₃, e₃, hj₃⟩ := auto plCh_exec (P := P) hC (ℓ - 2) d₂ (p + 1) u k
      ptr e₂.wb_right kK₂.r02 _ _
      _ _
      _ kK₂.r17 kK₂.r18 kK₂.r20
    have ex : Exec P W plRun d d' (j₁ + (1 + j₃ + 1) + 2) :=
      .ifLtN_false (by grind [PlConst.r20])
        (e₁ ;; .ifLtN_true (by grind [PlConst.r01]) (e₂ ;; e₃))
    grind
  · -- wrap-around: two chunk loops
    have hrl : runLeaves n C p a ℓ = chunks C (p + 1) u (n - 1 - u) ++
        chunks C (p + 1 + (n - u)) 0 (ℓ - 2 - (n - u)) := by
      grind [runLeaves]
    set ch₁ := chunks C (p + 1) u (n - 1 - u) with hch₁
    set ch₂ := chunks C (p + 1 + (n - u)) 0 (ℓ - 2 - (n - u)) with hch₂
    rw [hrl, List.length_append] at hWt hWk ⊢
    -- the first segment
    have e₂ := Exec.subN (P := P) w₁ 219014 219026 219022
    set d₂ := { d₁ with nreg := upd d₁.nreg 219014 (d₁.nreg 219026 - d₁.nreg 219022) }
      with hd₂
    have kK₂ := kK.keep fun r hr => auto (show ∀ r, r ≠ 219014 → d₂.nreg r = d₁.nreg r by grind) r
    obtain ⟨d₃, j₃, e₃, hj₃, c16, c04, cL, cm, cf⟩ := auto plCh_exec (P := P) hC (n - 1 - u) d₂
      (p + 1) u k ptr e₂.wb_right kK₂.r02 (by grind [PlConst.r26])
      _ _
      _ _ kK₂.r17 kK₂.r18 kK₂.r20
    rw [← hch₁] at c16 c04 cL cm hj₃
    have g₃ := cf.1
    have kK₃ := kK₂.keep fun r hr => g₃ r (by simp only [Bch, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)
    have t07 : d₃.nreg 219007 = p := by
      grind
    have t22 : d₃.nreg 219022 = u := by grind
    have t23 : d₃.nreg 219023 = ℓ - 2 := by grind
    -- the arguments of the second segment
    obtain ⟨d₄, j₄, e₄, hj₄, s12, s13, s14, s16, s04, gs, ms⟩ : runsEq P W (block [.subN 219025 219001 219022, .addN 219012 219007 219018,
          .addN 219012 219012 219025, .copyN 219013 219017, .subN 219014 219023 219025]) d₃ 5 d₄,
      d₄.nreg 219012 = p + 1 + (n - u) ∧ d₄.nreg 219013 = 0 ∧
        d₄.nreg 219014 = ℓ - 2 - (n - u) ∧ d₄.nreg 219016 = ptr + 3 * ch₁.length ∧
        d₄.nreg 219004 = k + ch₁.length ∧
        (agreesOn r d₄ d₃, ¬ (219012 ≤ r ∧ r ≤ 219014) → r ≠ 219025) ∧
        d₄.nmem = d₃.nmem := by
      have q01 := kK₃.r01; have e := e₃.wb_right
      exec_block
      all_goals try (config_simp; (try simp only [q01, t22, t07, kK₃.r18, kK₃.r17, t23]); omega)
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun r h1 h2 => ?_, rfl⟩ <;> config_simp <;>
        (try simp only [q01, t22, t07, kK₃.r18, kK₃.r17, t23, c16, c04])
      first | rfl | (simp only [Machine.upd_apply]; split_ifs <;> omega)
    have kK₄ := kK₃.keep fun r hr => auto gs r
    obtain ⟨d', j₅, e₅, hj₅, c16', c04', cL', cm', cf'⟩ := auto plCh_exec (P := P) hC
      (ℓ - 2 - (n - u)) d₄ (p + 1 + (n - u)) 0 (k + ch₁.length) (ptr + 3 * ch₁.length)
      e₄.wb_right kK₄.r02 s14 s12 s13 s16 s04 kK₄.r17 kK₄.r18 kK₄.r20
    rw [← hch₂] at c16' c04' cL' cm' hj₅
    refine ⟨d', _, .ifLtN_false (by grind [PlConst.r20])
          (e₁ ;; .ifLtN_false (by grind [PlConst.r01]) ((e₂ ;; .skip e₂.wb_right) ;; e₃ ;; e₄ ;; e₅)), by omega, by omega, by omega, ?_, ?_, ?_⟩
    · refine clAt_append (clAt_congr cL fun x h1 h2 => ?_) ?_
      all_goals grind
    · intro x hx
      grind
    · have f₂ := exec_frameM e₂ (by decide : wrM Brun (.instr (.subN 219014 219026 219022)) = true)
      have f₄ := exec_frameM e₄ (by decide : wrM Brun
        (block [.subN 219025 219001 219022, .addN 219012 219007 219018,
          .addN 219012 219012 219025, .copyN 219013 219017, .subN 219014 219023 219025]) = true)
      grind
