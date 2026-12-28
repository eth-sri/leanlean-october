module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvLoopStartL

/-!
# The sweep (WP-D), stage 3: the start of the event loop (task L0, RAM part 5: the log record)

`stores a rs`: store the registers `rs` at the address in `a`, `a + 1`, …; `stLog`: the first log
record `(kE, kH, kN, kL … kL + 3)` at `lB`, `lC := 1`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo

@[expose] public section

/-- Store the registers `rs` at consecutive addresses from the value of `a`. -/
def stores (a : ℕ) : List ℕ → Stmt
  | [] => .skip
  | r :: rs => .instr (.storeN a r) ;; .instr (.addN a a K1) ;; stores a rs

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- **Consecutive stores.** -/
theorem stores_irs (hK : Consts c₀) {a : ℕ} (ha : IScr a) :
    ∀ (rs : List ℕ) (c : Config), IInv W c₀ c → c₀.nreg ALLOC ≤ c.nreg a → (∀ r ∈ rs, r ≠ a) →
      c.nreg a + rs.length ≤ W →
      IRS P W c₀ (stores a rs) c (2 * rs.length) fun c' => c'.nreg a = c.nreg a + rs.length ∧
        keeps c' c [a] ∧
        ∀ x, c'.nmem x = if c.nreg a ≤ x ∧ x < c.nreg a + rs.length then
          c.nreg (rs.getD (x - c.nreg a) 0) else c.nmem x
  | [], c, hI, _, _, _ => auto IRS.skip
  | r :: rs, c, hI, hA, hr, hW => by
    refine IRS.seq (K₂ := 1 + 2 * rs.length) (IRS.store hI hA) ?_ |>.mono
      (by grind) fun _ h => h
    rintro c₁ hI₁ - - rfl
    set c₁ := { c with nmem := upd c.nmem (c.nreg a) (c.nreg r) } with hc₁
    have hk1' : c.nreg K1 = 1 := (hK.fix hI₁).2.1
    have ea : c₁.nreg a = c.nreg a := rfl
    refine IRS.seq (IRS.instr1 hI₁
      ⟨ha, by grind⟩) ?_
    rintro c₂ hI₂ - - rfl
    have v2 : ({ c₁ with nreg := regI c₁.nmem (.addN a a K1) c₁.nreg }).nreg a =
        c.nreg a + 1 := by simp [regI, hk1', hc₁]
    have o2 : ∀ q, q ≠ a →
        ({ c₁ with nreg := regI c₁.nmem (.addN a a K1) c₁.nreg }).nreg q = c.nreg q :=
      fun q hq => by simp [regI, upd_other _ _ _ hq, hc₁]
    refine (auto stores_irs hK ha rs).mono
      le_rfl ?_
    grind

/-- The registers of the log record. -/
def lsLogRegs : List ℕ := [kE, kH, kN, kL, kL + 1, kL + 2, kL + 3]

/-- **The first log record.** -/
def stLog : Stmt := .instr (.copyN zX lB) ;; stores zX lsLogRegs ;; .instr (.constN lC 1)

set_option maxRecDepth 20000 in
theorem stLog_irs (hK : Consts c₀) (hI : IInv W c₀ c) (hlB : c₀.nreg ALLOC ≤ c.nreg lB)
    (hroom : c.nreg lB + 7 ≤ W) :
    IRS P W c₀ stLog c 16 (fun c' => c'.nreg lC = 1 ∧
      keeps c' c [zX, lC] ∧
      (∀ x, x < c.nreg lB ∨ c.nreg lB + 7 ≤ x → c'.nmem x = c.nmem x) ∧
      c'.nmem (c.nreg lB) = c.nreg kE ∧ c'.nmem (c.nreg lB + 1) = c.nreg kH ∧
      c'.nmem (c.nreg lB + 2) = c.nreg kN ∧
      ∀ i, i < 4 → c'.nmem (c.nreg lB + 3 + i) = c.nreg (kL + i)) := by
  have hzX : IScr zX := by grind
  refine IRS.seq (K₂ := 14 + 1) (IRS.instr1 (i := .copyN zX lB) hI hzX) ?_ |>.mono
    (by norm_num) fun _ h => h
  rintro c₁ hI₁ - - rfl
  have v1 : ({ c with nreg := regI c.nmem (.copyN zX lB) c.nreg }).nreg zX = c.nreg lB := by
    simp [regI]
  have o1 : ∀ q, q ≠ zX → ({ c with nreg := regI c.nmem (.copyN zX lB) c.nreg }).nreg q =
      c.nreg q := fun q hq => by simp [regI, upd_other _ _ _ hq]
  have hne : ∀ r ∈ lsLogRegs, r ≠ zX := by
    intro r hr; simp only [lsLogRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    grind
  refine IRS.seq (auto stores_irs hK hzX lsLogRegs _ hI₁ _ hne
    (by rw [v1]; simp [lsLogRegs]; omega)) ?_
  rintro c₂ hI₂ - - ⟨e1, e2, e3⟩
  rw [v1] at e3
  refine (IRS.instr1 (i := .constN lC 1) hI₂ ⟨by grind,
    by omega⟩).mono le_rfl ?_
  rintro c' rfl
  have hlen : lsLogRegs.length = 7 := rfl
  have val : ∀ k, k < 7 → c₂.nmem (c.nreg lB + k) = c.nreg (lsLogRegs.getD k 0) := by
    intro k hk
    rwd [e3, ite_eq_left, Nat.add_sub_cancel_left, o1 _ ?_]
    grind
  refine ⟨by simp [regI], fun q h1 h2 => ?_, fun x hx => ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · simp only [regI]
    grind
  · rwd [e3, ite_eq_right]
  · grind [lsLogRegs]
  · grind [lsLogRegs]
  · show c₂.nmem _ = _; grind [lsLogRegs]
  · show c₂.nmem _ = _
    have := auto val (3 + i)
    rw [← Nat.add_assoc] at this
    rw [this]
    interval_cases i <;> simp [lsLogRegs]
