module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranRamBody

/-!
# WP-F, RAM part 5: statements with stores, and the filtering append loop

* `wrS B s`: every instruction of `s` writes a register of `B` or stores into natural memory;
  `exec_frameS`: such a statement changes no other register, no real register or memory outside
  `B` and not the output.
* `appLoop rs rn`: append the entries `≠ c` (`c = r62`) of the list at `rs` of length `rn` to the
  scratch list at `r44` of length `r100` (`appLoop_exec`).
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {P : Polygon} {W k i rs rn S T D' cc ℓ₀ : ℕ} {l₁ l₂ l P₀ : List ℕ}

/-- A register write accepted by `B`, or a natural store. -/
def wrSOK (B : ℕ → Bool) : Instr → Bool
  | .storeN _ _ => true
  | i => wrOK B i

/-- Every instruction of the statement satisfies `wrSOK B`. -/
def wrS (B : ℕ → Bool) : Stmt → Bool
  | .skip => true
  | .instr i => wrSOK B i
  | .seq s t => wrS B s && wrS B t
  | .ifLtN _ _ t e => wrS B t && wrS B e
  | .ifLtR _ _ t e => wrS B t && wrS B e
  | .whileLtN _ _ b => wrS B b
  | .whileLtR _ _ b => wrS B b

/-- Registers outside `B`, real memory and the output agree. -/
def FrameS (B : ℕ → Bool) (c c' : Config) : Prop :=
  (agreesOn r c' c, B r = false) ∧ (∀ r, B r = false → c'.rreg r = c.rreg r) ∧
    c'.rmem = c.rmem ∧ c'.output = c.output

theorem FrameS.trans {B : ℕ → Bool} {c₁ c₂ c₃ : Config} (h₁ : FrameS B c₁ c₂)
    (h₂ : FrameS B c₂ c₃) : FrameS B c₁ c₃ :=
  ⟨fun r hr => (h₂.1 r hr).trans (h₁.1 r hr), fun r hr => (h₂.2.1 r hr).trans (h₁.2.1 r hr),
    h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

/-- **Frame of a statement with stores.** -/
theorem exec_frameS {B : ℕ → Bool} {s : Stmt} {c c' : Config}
    (h : Exec P W s c c' k) (hs : wrS B s = true) : FrameS B c c' := by
  induction h with
  | skip _ => grind [FrameS]
  | @instr ins c c' _ he _ _ =>
    simp only [wrS] at hs
    cases ins <;> simp only [wrSOK, wrOK, Bool.false_eq_true] at hs <;>
      simp only [Instr.effect, Option.some.injEq] at he <;>
      (try split at he) <;> (try simp only [Option.some.injEq, reduceCtorEq] at he) <;> subst he <;>
      refine ⟨by grind, by grind, rfl, rfl⟩ <;>
      first_rfl
  | seq _ _ ih₁ ih₂ =>
    grind [wrS, FrameS.trans]
  | ifLtN_true _ _ ih =>
    grind [wrS]
  | ifLtN_false _ _ ih =>
    grind [wrS]
  | ifLtR_true _ _ ih =>
    grind [wrS]
  | ifLtR_false _ _ ih =>
    grind [wrS]
  | whileLtN_false _ _ => grind [FrameS]
  | whileLtN_true _ _ _ ih₁ ih₂ => exact (ih₁ hs).trans (ih₂ hs)
  | whileLtR_false _ _ => grind [FrameS]
  | whileLtR_true _ _ _ ih₁ ih₂ => exact (ih₁ hs).trans (ih₂ hs)

/-! ## The filtering append loop -/

/-- Append `r102` to the scratch list (`r44` base, `r100` length). -/
def appendV : Stmt := block [.addN 90105 90044 90100, .storeN 90105 90102, .addN 90100 90100 90019]

/-- One step: `v := m[rs + t]`; append `v` if `v ≠ c`; `t := t + 1`. -/
def appBody (rs : ℕ) : Stmt :=
  block [.addN 90105 rs 90101, .loadN 90102 90105] ;;
    .ifLtN 90102 90062 appendV (.ifLtN 90062 90102 appendV .skip) ;;
      .instr (.addN 90101 90101 90019)

/-- The loop over `t < r rn`. -/
def appLoop (rs rn : ℕ) : Stmt := .whileLtN 90101 rn (appBody rs)

/-- The registers the loop writes. -/
def Bapp (r : ℕ) : Bool := decide (r = 90100) || decide (r = 90101) || decide (r = 90102) ||
  decide (r = 90105)

attribute [grind =] Bapp

/-- The facts the loop keeps. -/
structure AppI (W rs rn S T D' cc ℓ₀ : ℕ) (l P₀ : List ℕ) (m₀ : ℕ → ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  t_le : c.nreg 90101 ≤ l.length
  len : c.nreg 90100 = ℓ₀ + ((l.take (c.nreg 90101)).filter (· != cc)).length
  tmp : ∀ i, i < c.nreg 90100 →
    c.nmem (T + i) = (P₀ ++ (l.take (c.nreg 90101)).filter (· != cc)).getD i 0
  frame : ∀ a, (a < T + ℓ₀ ∨ T + D' ≤ a) → c.nmem a = m₀ a
  rs : c.nreg rs = S
  rn : c.nreg rn = l.length
  r62 : c.nreg 90062 = cc
  r44 : c.nreg 90044 = T
  r19 : c.nreg 90019 = 1

theorem take_succ_filter (l : List ℕ) (t cc : ℕ) (ht : t < l.length) :
    (l.take (t + 1)).filter (· != cc) =
      (l.take t).filter (· != cc) ++ if l.getD t 0 != cc then [l.getD t 0] else [] := by
  rw [List.take_add_one, List.filter_append, List.getElem?_eq_getElem ht]
  grind

theorem getD_append_left (h : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  grind

theorem getD_append_len (l₁ : List ℕ) (v : ℕ) (l₂ : List ℕ) :
    (l₁ ++ v :: l₂).getD l₁.length 0 = v := by
  grind

/-- **The filtering append loop.** -/
theorem appLoop_exec (c : Config)
    (hrs : rs ≠ 90100 ∧ rs ≠ 90101 ∧ rs ≠ 90102 ∧ rs ≠ 90105 ∧ rs ≠ 90062 ∧ rs ≠ 90044 ∧
      rs ≠ 90019)
    (hrn : rn ≠ 90100 ∧ rn ≠ 90101 ∧ rn ≠ 90102 ∧ rn ≠ 90105 ∧ rn ≠ 90062 ∧ rn ≠ 90044 ∧
      rn ≠ 90019 ∧ rn ≠ rs)
    (hw : WordsBounded W c) (h101 : c.nreg 90101 = 0) (h100 : c.nreg 90100 = ℓ₀)
    (hP : P₀.length = ℓ₀) (hP₀ : ∀ i, i < ℓ₀ → c.nmem (T + i) = P₀.getD i 0)
    (hS : c.nreg rs = S) (hN : c.nreg rn = l.length) (h62 : c.nreg 90062 = cc)
    (h44 : c.nreg 90044 = T) (h19 : c.nreg 90019 = 1)
    (hsrc : ∀ t, t < l.length → c.nmem (S + t) = l.getD t 0)
    (hdisj : ∀ t, t < l.length → S + t < T ∨ T + D' ≤ S + t)
    (hroom : ℓ₀ + l.length ≤ D') (hTW : T + D' ≤ W) (hSW : S + l.length ≤ W) :
    runs P W (appLoop rs rn) c (14 * l.length + 2) c',
      c'.nreg 90100 = ℓ₀ + (l.filter (· != cc)).length ∧
      (∀ i, i < c'.nreg 90100 → c'.nmem (T + i) = (P₀ ++ l.filter (· != cc)).getD i 0) ∧
      (∀ a, (a < T + ℓ₀ ∨ T + D' ≤ a) → c'.nmem a = c.nmem a) ∧
      FrameS Bapp c c' := by
  obtain ⟨r1, r2, r3, r4, -⟩ := hrs
  obtain ⟨n1, n2, n3, n4, -⟩ := hrn
  have hWB : ∀ c₁ : Config, AppI W rs rn S T D' cc ℓ₀ l P₀ c.nmem c₁ → WordsBounded W c₁ :=
    fun _ h => h.wb
  have I0 : AppI W rs rn S T D' cc ℓ₀ l P₀ c.nmem c :=
    ⟨hw, by omega, by grind, by grind, by omega, hS, hN, h62, h44, h19⟩
  obtain ⟨c', k, e, I', hx, hk⟩ := Exec.whileLtN_bounded (P := P) (a := 90101) (b := rn)
    (body := appBody rs) (AppI W rs rn S T D' cc ℓ₀ l P₀ c.nmem)
    (fun d => l.length - d.nreg 90101) 12 hWB
    (fun d hI ht => by
      obtain ⟨hwd, ht_le, hlen, htmp, hfr, hrs', hrn', h62'⟩ := hI
      rw [hrn'] at ht
      set t := d.nreg 90101 with htdef
      have hflen : ((l.take t).filter (· != cc)).length ≤ t := by
        grind
      -- load `v`
      obtain ⟨d₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.addN 90105 rs 90101,
          .loadN 90102 90105]) d 2 d₁,
        (d₁.nreg 90102 = l.getD t 0 ∧
          keeps d₁ d [90105, 90102] ∧ d₁.nmem = d.nmem) := by
        exec_block
        all_goals grind
      obtain ⟨q102, qr, qm⟩ := q
      have hfs := take_succ_filter l t cc ht
      have hv : d₁.nreg 90062 = cc := by grind
      -- the increment and the invariant, from the state after the (possible) append
      have fin : ∀ d₂ k₂, WordsBounded W d₂ → k₂ ≤ 8 →
          Exec P W (.ifLtN 90102 90062 appendV (.ifLtN 90062 90102 appendV .skip)) d₁ d₂ k₂ →
          (keeps d₂ d [90105, 90102, 90100]) →
          d₂.nreg 90100 = ℓ₀ + ((l.take (t + 1)).filter (· != cc)).length →
          (∀ i, i < d₂.nreg 90100 → d₂.nmem (T + i) =
            (P₀ ++ (l.take (t + 1)).filter (· != cc)).getD i 0) →
          (∀ a, (a < T + ℓ₀ ∨ T + D' ≤ a) → d₂.nmem a = c.nmem a) →
          runs P W (.ifLtN 90102 90062 appendV
            (.ifLtN 90062 90102 appendV .skip) ;; .instr (.addN 90101 90101 90019)) d₁ 10 d₄,
            AppI W rs rn S T D' cc ℓ₀ l P₀ c.nmem d₄ ∧ d₄.nreg 90101 = t + 1 := by
        intro d₂ k₂ hw₂ hk₂ ex₂ r2' l2 t2 f2
        have e19 : d₂.nreg 90019 = 1 := by grind
        have e101 : d₂.nreg 90101 = t := by grind
        obtain ⟨d₅, ex, v101, vr⟩ : ∃ d₅, Exec P W (.instr (.addN 90101 90101 90019)) d₂ d₅ 1 ∧
            d₅.nreg 90101 = t + 1 ∧ keeps d₅ d₂ [90101] ∧
            d₅.nmem = d₂.nmem :=
          ⟨_, auto Exec.addN hw₂ 90101 90101 90019,
            by grind, by grind, rfl⟩
        refine ⟨_, _, ex₂ ;; ex, by omega, ⟨ex.wb_right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          v101⟩ <;> grind
      have key : runs P W (.ifLtN 90102 90062 appendV
          (.ifLtN 90062 90102 appendV .skip) ;; .instr (.addN 90101 90101 90019)) d₁ 10 d₄,
        AppI W rs rn S T D' cc ℓ₀ l P₀ c.nmem d₄ ∧ d₄.nreg 90101 = t + 1 := by
        by_cases hne : l.getD t 0 = cc
        · -- skip
          have hfs' : (l.take (t + 1)).filter (· != cc) = (l.take t).filter (· != cc) := by
            grind
          refine fin d₁ _ e₁.wb_right (by omega) (auto .ifLtN_false _ (auto .ifLtN_false _ (.skip e₁.wb_right)))
            (by grind) ?_ ?_ ?_
          all_goals grind
        · -- append
          obtain ⟨d₂, k₂, e₂, hk₂, l2, m2, r2'⟩ := (show ∀ d₂ : Config, WordsBounded W d₂ → d₂.nreg 90102 = l.getD t 0 →
          (keeps d₂ d [90105, 90102]) → d₂.nmem = d.nmem →
          runsEq P W appendV d₂ 3 d₃,
            d₃.nreg 90100 = d.nreg 90100 + 1 ∧ d₃.nmem = upd d.nmem (T + d.nreg 90100) (l.getD t 0)
            ∧ (keeps d₃ d [90105, 90102, 90100]) by
              intro d₂ hw₂ v2 r2' m2
              exec_block
              all_goals grind) d₁ e₁.wb_right q102 qr qm
          have post : ∀ k₀, k₀ ≤ 5 → Exec P W (.ifLtN 90102 90062 appendV
              (.ifLtN 90062 90102 appendV .skip)) d₁ d₂ (k₂ + k₀) →
              runs P W (.ifLtN 90102 90062 appendV
                (.ifLtN 90062 90102 appendV .skip) ;; .instr (.addN 90101 90101 90019)) d₁ 10 d₄,
                AppI W rs rn S T D' cc ℓ₀ l P₀ c.nmem d₄ ∧ d₄.nreg 90101 = t + 1 := by
            intro k₀ hk₀ ex₀
            refine fin d₂ _ ex₀.wb_right (by omega) ex₀ r2' ?_ ?_ ?_
            · grind
            · intro i hi
              rw [m2]
              by_cases hil : i = d.nreg 90100
              · grind [getD_append_len]
              · simp only [upd, show T + i ≠ T + d.nreg 90100 by omega, ite_false]
                grind [getD_append_left]
            · intro a ha
              rw [m2]
              simp only [upd]
              grind
          by_cases hlt : l.getD t 0 < cc
          · exact auto post 1 _ (auto .ifLtN_true)
          · exact auto post 3 _ (auto (Exec.ifLtN_false (by omega)
              (auto .ifLtN_true)).cast)
      obtain ⟨d₄, k₄, e₄, hk₄, I₄, t₄⟩ := key
      exact ⟨d₄, k₁ + k₄, e₁ ;; e₄, I₄, by grind⟩) I0
  obtain ⟨hw', ht', hlen', htmp', hfr', -, hrn', -, -, -⟩ := I'
  rw [hrn'] at hx
  rw [show c'.nreg 90101 = l.length by omega, List.take_length] at hlen' htmp'
  refine ⟨c', k, e, ?_, hlen', htmp', hfr', exec_frameS e (by simp [wrS, appBody, appendV, block, wrSOK, wrOK, Bapp])⟩
  omega
