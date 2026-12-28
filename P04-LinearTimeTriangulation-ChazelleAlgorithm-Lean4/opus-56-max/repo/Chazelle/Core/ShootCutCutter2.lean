module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutCutter

/-!
# WP-G, part 35: the arc-cutter's set-up and finish

* `cutInit`: the record pointer `A₀ + 1`, the list base `A₀`, the count `0`, and the limit
  `LIM = A₀ + 1 + 14700 (t + 1)` with `2^t ≥ γ` the first power of two (so `Nmax = 2100 (t + 1)`
  records fit, more than the core hands);
* `cutFin`: the count into the list header, the list address into `150010`, and the allocator
  raised one by one to the end of the list (so that it grows by at most the step count).
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs

@[expose] public section

variable {P : Polygon} {W a b γ A₀ Nmax : ℕ} {m₀ : ℕ → ℕ}

/-- The doubling loop of the limit. -/
def cutLimBody : Stmt := block [.addN 140009 140009 140009, .addN 140007 140007 140008]

/-- The constants of the set-up. -/
def cutInitA : Stmt :=
  block [.constN 140003 1, .constN 140006 0, .constN 140008 14700, .constN 140002 0,
    .constN 140009 1]

/-- The pointers of the set-up. -/
def cutInitB : Stmt := block [.copyN 140001 ALLOC, .addN 140000 ALLOC 140003]

/-- The set-up of the arc-cutter. -/
def cutInit : Stmt :=
  cutInitA ;; cutInitB ;; .instr (.addN 140007 140000 140008) ;;
    .whileLtN 140009 150009 cutLimBody

/-- Raise the allocator one by one to the end of the list. -/
def cutBump : Stmt := .whileLtN ALLOC 140000 (.instr (.addN ALLOC ALLOC 140003))

/-- The finish of the arc-cutter. -/
def cutFin : Stmt := block [.storeN 140001 140002, .copyN 150010 140001] ;; cutBump

/-- **The arc-cutter.** -/
def cutter : Stmt := cutInit ;; core cutEmit ;; cutFin

/-- A `while` loop with a potential that pays for its steps, and a quantity that grows by at
most the step count. -/
theorem whileLtN_potential_lb' {body : Stmt}
    (I : Config → Prop) (Φ ψ : Config → ℕ) (hI : ∀ c, I c → WordsBounded W c)
    (hbody : ∀ c, I c → c.nreg a < c.nreg b →
      ∃ c' k, Exec P W body c c' k ∧ I c' ∧ Φ c' + k + 2 ≤ Φ c ∧ ψ c' ≤ ψ c + k)
    {c : Config} (hc : I c) :
    ∃ c' k, Exec P W (.whileLtN a b body) c c' k ∧ I c' ∧ ¬ c'.nreg a < c'.nreg b ∧
      k ≤ Φ c + 2 ∧ ψ c' ≤ ψ c + k := by
  induction_hn

section
variable (d : Config) (hw : WordsBounded W d)
include hw

/-- **The set-up of the arc-cutter.** -/
theorem cutInit_exec
    (hm : sameBelow A₀ d.nmem m₀) (h09 : d.nreg 150009 = γ)
    (hA : d.nreg ALLOC = A₀) (hγW : 2 * γ ≤ W)
    (hroom : A₀ + 14700 * Nat.clog 2 γ + 14708 ≤ W) :
    ∃ d' k Nmax, Exec P W cutInit d d' k ∧ k ≤ 5 * Nat.clog 2 γ + 20 ∧
      CutI W A₀ Nmax m₀ [] d' ∧ 2100 * Nat.log 2 γ + 2100 ≤ Nmax ∧
      (agreesOn x d' d, x / 10000 ≠ 14) ∧ d'.nmem = d.nmem := by
  have_hAl
  have hW1 : A₀ + 14708 ≤ W := by omega
  obtain ⟨da, ka, ea, hka, a03, a06, a08, a02, a09, ra, ma⟩ : runsEq P W cutInitA d 5 d₁,
    d₁.nreg 140003 = 1 ∧ d₁.nreg 140006 = 0 ∧ d₁.nreg 140008 = 14700 ∧
      d₁.nreg 140002 = 0 ∧ d₁.nreg 140009 = 1 ∧
      (agreesOn x d₁ d, x / 10000 ≠ 14) ∧ d₁.nmem = d.nmem := by
    clear hroom hγW hm hA h09
    exec_block
    all_goals first | omega | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, by grind, rfl⟩
    all_goals grind
  have hAa : da.nreg 9999 = A₀ := by grind
  obtain ⟨db, kb, eb, hkb⟩ : runsEq P W cutInitB da 2 d₁,
    d₁.nreg 140001 = A₀ ∧ d₁.nreg 140000 = A₀ + 1 ∧
      keeps d₁ da [140001, 140000] ∧ d₁.nmem = da.nmem := by
    have ew := ea.wb_right
    clear hroom hγW hm hA h09 ea ra
    unfold cutInitB
    rw [hAl]
    exec_block
    all_goals grind
  have b08 : db.nreg 140008 = 14700 := by grind
  have ec := auto Exec.addN (P := P) eb.wb_right 140007 140000 140008
  set d₁ := ({ db with nreg := upd db.nreg 140007 (db.nreg 140000 + db.nreg 140008) })
    with hd₁
  have r₁ : agreesOn x d₁ d, x / 10000 ≠ 14 := by grind
  have o03 : d₁.nreg 140003 = 1 := by grind
  have o06 : d₁.nreg 140006 = 0 := by grind
  have o08 : d₁.nreg 140008 = 14700 := by grind
  have o01 : d₁.nreg 140001 = A₀ := by grind
  have o00 : d₁.nreg 140000 = A₀ + 1 := by grind
  have o02 : d₁.nreg 140002 = 0 := by grind
  have o09 : d₁.nreg 140009 = 1 := by grind
  have o07 : d₁.nreg 140007 = A₀ + 1 + 14700 := by
    grind
  have m₁ : d₁.nmem = d.nmem := by
    grind
  -- the doubling loop
  obtain ⟨T, hT⟩ : ∃ T, Nat.clog 2 γ = T := by grind
  rw [hT] at hroom
  let Inv : Config → Prop := fun c => WordsBounded W c ∧ c.nmem = d.nmem ∧
    (agreesOn x c d, x / 10000 ≠ 14) ∧ c.nreg 140003 = 1 ∧ c.nreg 140006 = 0 ∧
    c.nreg 140008 = 14700 ∧ c.nreg 140001 = A₀ ∧ c.nreg 140000 = A₀ + 1 ∧ c.nreg 140002 = 0 ∧
    ∃ t, c.nreg 140009 = 2 ^ t ∧ c.nreg 140007 = A₀ + 1 + (14700 * t + 14700) ∧ t ≤ T
  have I₁ : Inv d₁ := ⟨ec.wb_right, m₁, r₁, o03, o06, o08, o01, o00, o02, 0, by omega,
    by omega, Nat.zero_le _⟩
  obtain ⟨d₂, k₂, e₂, I₂, hx₂, hk₂⟩ := Exec.whileLtN_bounded (b := 150009)
    (body := cutLimBody) Inv
    (fun c => T + 1 - (Nat.log 2 (c.nreg 140009))) 2 (fun c hc => hc.1)
    (fun c ⟨hw', hm', hr', h3, h6, h8, h1, h0, h2, t, h9, h7, ht⟩ hlt => by
      have_g9_2
      have hW7 : A₀ + 1 + (14700 * t + 14700) + 14700 ≤ W := by
        grind
      unfold cutLimBody
      obtain ⟨c', k, e, hk, o9, o7⟩ : runsEq P W (block [.addN 140009 140009 140009,
          .addN 140007 140007 140008]) c 2 c',
        c'.nreg 140009 = 2 ^ (t + 1) ∧
          c'.nreg 140007 = A₀ + 1 + (14700 * t + 14700) + 14700 ∧
          keeps c' c [140009, 140007] ∧ c'.nmem = c.nmem := by
        have h2W : 2 ^ t + 2 ^ t ≤ W := by omega
        clear hroom hγW hm hmul hlt
        exec_block
        all_goals grind
      refine ⟨c', k, e, ⟨e.wb_right, by grind, by grind, by grind,
        by grind, by grind,
        by grind, by grind,
        by grind, t + 1, o9, by grind⟩,
        by omega, ?_⟩
      rw [o9, h9, Nat.log_pow (by norm_num), Nat.log_pow (by norm_num)]
      omega) I₁
  obtain ⟨hw₂, hm₂, hr₂, h3, h6, h8, h1, h0, h2, t, h9, h7⟩ := I₂
  have_g9
  refine ⟨d₂, ka + (kb + (1 + k₂)), 2100 * t + 2100, ea ;; eb ;; ec ;; e₂, ?_,
    ⟨by grind, h1, h3, h6, by grind, by linarith, by grind,
    by grind,
    by grind, fun i hi => by grind⟩, by omega, hr₂, hm₂⟩
  omega

/-- **The finish of the arc-cutter.** -/
theorem cutFin_exec {ps : List Pc}
 (hI : CutI W A₀ Nmax m₀ ps d) (hq : ps.length ≤ Nmax) :
    ∃ d' k, Exec P W cutFin d d' k ∧ k ≤ 21 * ps.length + 10 ∧ d'.nreg 150010 = A₀ ∧
      d'.nmem A₀ = ps.length ∧ (∀ a, a ≠ A₀ → d'.nmem a = d.nmem a) ∧
      d'.nreg ALLOC = A₀ + 1 + 7 * ps.length ∧ d'.nreg ALLOC ≤ d.nreg ALLOC + k ∧
      keeps d' d [ALLOC, 150010] ∧ sameRest d' d := by
  obtain ⟨hA, hB, h1, -, -, hLW, -, hp, hc, -⟩ := hI
  rw [min_eq_left hq] at hp hc
  obtain ⟨d₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.storeN 140001 140002, .copyN 150010 140001]) d 2 d₁,
    d₁.nreg 150010 = A₀ ∧ d₁.nmem A₀ = ps.length ∧ (∀ a, a ≠ A₀ → d₁.nmem a = d.nmem a) ∧
      keeps d₁ d [150010] ∧ sameRest d₁ d := by
    exec_block
    grind
  set E := A₀ + 1 + 7 * ps.length with hE
  let Inv : Config → Prop := fun c => WordsBounded W c ∧ c.nreg ALLOC ≤ E ∧
    keeps c d₁ [ALLOC] ∧ c.nmem = d₁.nmem ∧ c.rreg = d₁.rreg ∧
    c.rmem = d₁.rmem ∧ c.output = d₁.output
  have a0 : d₁.nreg ALLOC = A₀ := by grind
  obtain ⟨d₂, k₂, e₂, ⟨hw₂⟩, hx₂, hk₂⟩ :=
    auto whileLtN_potential_lb' (P := P) (W := W) (a := ALLOC)
    (body := .instr (.addN ALLOC ALLOC 140003)) Inv (fun c => 3 * (E - c.nreg ALLOC))
    (fun c => c.nreg ALLOC) _
    (fun c ⟨hw', hA', hr', hm', hrr', hrm', ho'⟩ ht => by
      have e3 : c.nreg 140003 = 1 := by grind
      rw [show c.nreg 140000 = E by grind] at ht
      have ex := auto Exec.addN (P := P) hw' ALLOC ALLOC 140003
      refine (by grind [WordsBounded])
      all_goals grind)
    ⟨e₁.wb_right, by omega, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  rw [show d₂.nreg 140000 = E by grind] at hx₂
  refine ⟨d₂, k₁ + k₂, by exact e₁ ;; e₂, ?_, ?_, ?_, by grind,
    by omega, ?_, by grind⟩
  all_goals grind
