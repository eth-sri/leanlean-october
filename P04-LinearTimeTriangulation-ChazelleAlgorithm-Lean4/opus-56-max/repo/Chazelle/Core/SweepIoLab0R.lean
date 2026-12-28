module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoLab0M

/-!
# The sweep RAM (WP-D), answers: the label candidates of a side-0 query, the slots

The region list of the label shot ends with twelve **slots**: for the log entries `e` in
`eR0, eR1, eR2` and the label places `k = 0 … 3`, the label `l_k` of the log record `e` if
`e < E` and `k < n_e`, otherwise the first word of the list (a region of the gap part).

* `slotS e k`: one slot, stored at the allocator (`put1`);
* `slot_irs`: its run step, the value `slotVal`.
-/

namespace Chazelle.Core.SweepIo

namespace Lab0

open Machine Machine.Stmt Programs SweepRam

@[expose] public section

/-! ## Registers -/

variable {q e k : ℕ}

def eR0 : ℕ := sw 4030
def eR1 : ℕ := sw 4031
def eR2 : ℕ := sw 4032
def sV : ℕ := sw 4033
def sA : ℕ := sw 4034
def sX : ℕ := sw 4035
def sN : ℕ := sw 4036
def sE : ℕ := sw 4037

/-! ## A slot -/

/-- The address of the labels of the log record `e` (`sA`) and its label count (`sN`). -/
def addrL (e : ℕ) : List Instr :=
  [.copyN sE e, .addN sA sE sE, .addN sA sA sA, .addN sA sA sE, .addN sA sA sE, .addN sA sA sE,
    .addN sA sA (sw 300), .addN sX sA K2, .loadN sN sX, .addN sA sA K3]

/-- The label at place `k`. -/
def labL (k : ℕ) : List Instr := [.addN sA sA k, .loadN sV sA]

/-- Store `sV` at the allocator. -/
def put1 : Stmt := block [.storeN ALLOC sV, .addN ALLOC ALLOC K1]

/-- **One slot.** -/
def slotS (e k : ℕ) : Stmt :=
  block [.loadN sV gL] ;;
    .ifLtN e (sw 301) (block (addrL e) ;; .ifLtN k sN (block (labL k)) .skip) .skip ;;
      put1

/-- The value of a slot. -/
def slotVal (m : ℕ → ℕ) (AL E g e k : ℕ) : ℕ :=
  if e < E ∧ k < m (AL + 7 * e + 2) then m (AL + 7 * e + 3 + k) else g

/-- The cost of a slot. -/
def slotK : ℕ := 19

attribute [grind =] eR0 eR1 eR2 sV sA sX sN sE slotK

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem put1_irs (hI : IInv W c₀ c) (hK : Consts c) (hroom : c.nreg ALLOC + 1 ≤ W) :
    IRS P W c₀ put1 c 2 (fun c' => c'.nreg ALLOC = c.nreg ALLOC + 1 ∧
      keeps c' c [ALLOC] ∧
      c'.nmem = upd c.nmem (c.nreg ALLOC) (c.nreg sV)) := by
  have_k1_2
  have hw := hI.hw
  have ex : runsEq P W (block [.storeN 9999 244033, .addN 9999 9999 240611]) c 2 c',
    c'.nreg 9999 = c.nreg 9999 + 1 ∧
      keeps c' c [9999] ∧
      c'.nmem = upd c.nmem (c.nreg 9999) (c.nreg 244033) ∧
      sameRest c' c := by
    exec_block
    all_goals grind
  obtain_c
  grind

/-- The registers of a slot. -/
def SlotW (r : ℕ) : Prop := r = sV ∨ r = sA ∨ r = sX ∨ r = sN ∨ r = sE

attribute [grind =] SlotW

section
variable (m f : ℕ → ℕ)

theorem addrL_val (e : ℕ) (hk2 : f K2 = 2) (hk3 : f K3 = 3) :
    regB m (addrL e) f sA = f (sw 300) + 7 * f e + 3 ∧
    regB m (addrL e) f sN = m (f (sw 300) + 7 * f e + 2) := by
  simp only [addrL, regB, regI, upd, sA, sX, sN, sE, K2, K3, sw]
  grind

theorem addrL_other (e : ℕ) (hq : ¬ SlotW q) : regB m (addrL e) f q = f q :=
  regB_other m (addrL e) f fun i hi => by
    simp only [addrL, List.mem_cons, List.not_mem_nil, or_false] at hi
    grind [dstI]

theorem addrL_ok (e : ℕ) (hk2 : f K2 = 2) (hk3 : f K3 = 3)
    (hb : f (sw 300) + 7 * f e + 3 ≤ W) : okB W m (addrL e) f := by
  simp only [addrL, okB, okI, regI, upd, sA, sX, sN, sE, K2, K3, sw]
  grind

theorem labL_val (k : ℕ) :
    regB m (labL k) f sV = m (f sA + f k) := by
  simp only [labL, regB, regI, upd, sA, sV, sw]
  grind

theorem labL_other (k : ℕ) (hq : ¬ SlotW q) : regB m (labL k) f q = f q :=
  regB_other m (labL k) f (by grind [labL, dstI])

theorem labL_ok (k : ℕ) (hb : f sA + f k ≤ W) : okB W m (labL k) f := by
  simp only [labL, okB, okI, sA, sV, sw] at hb ⊢
  grind

end

/-- **One slot**: its value is stored at the allocator. -/
theorem slot_irs (hI : IInv W c₀ c) (hK : Consts c₀) (he : ¬ SlotW e) (hk : ¬ SlotW k)
    (hk3 : c.nreg k ≤ 3) (hAL : c.nreg (sw 300) + 7 * c.nreg (sw 301) ≤ W)
    (hroom : c.nreg ALLOC + slotK ≤ W) :
    IRS P W c₀ (slotS e k) c slotK (fun c' => c'.nreg ALLOC = c.nreg ALLOC + 1 ∧
      (agreesOn r c' c, ¬ SlotW r → r ≠ ALLOC) ∧
      c'.nmem = upd c.nmem (c.nreg ALLOC) (slotVal c.nmem (c.nreg (sw 300)) (c.nreg (sw 301))
        (c.nmem (c.nreg gL)) (c.nreg e) (c.nreg k))) := by
  have nW : ∀ q, (q = ALLOC ∨ q = gL ∨ q = sw 300 ∨ q = sw 301 ∨ q = K1 ∨ q = K2 ∨ q = K3) →
      ¬ SlotW q := by
    intro q hq h
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      grind <;> simp [ALLOC, gL, K1, K2, K3, sV, sA, sX, sN, sE, sw] at h
  set v := slotVal c.nmem (c.nreg (sw 300)) (c.nreg (sw 301)) (c.nmem (c.nreg gL)) (c.nreg e)
    (c.nreg k) with hv
  unfold slotS slotK
  unfold slotK at hroom
  refine IRS.seq (K₂ := 16 + 2)
    (IRS.block [.loadN sV gL] hI ⟨auto (show ∀ j, 700 ≤ j → j < 10000 → IScr (240000 + j) by grind) 4033, trivial⟩) ?_
  rintro c₁ hI₁ hA₁ hA₁' rfl
  set c₁ := { c with nreg := regB c.nmem [.loadN sV gL] c.nreg } with hc₁
  have v1 : c₁.nreg sV = c.nmem (c.nreg gL) := by
    simp only [hc₁, regB, regI, upd, sV, sw]; simp
  have o1 : agreesOn q c₁ c, ¬ SlotW q := fun q hq =>
    regB_other _ _ _ (by grind [dstI])
  have hK₁ := hK.fix hI₁
  refine IRS.seq (Q₁ := fun c₂ => c₂.nreg sV = v ∧
      (agreesOn q c₂ c, ¬ SlotW q) ∧ c₂.nmem = c.nmem) ?_ ?_
  · refine IRS.ite (fun hlt => ?_) fun hlt => ?_
    · rw [o1 e he, auto o1] at hlt
      refine IRS.seq (K₂ := 4)
        (IRS.block (addrL e) hI₁ (auto addrL_ok _ _ e hK₁.2.2.2.2.2.1
          hK₁.2.2.2.2.2.2)) ?_
      rintro c₃ hI₃ hA₃ hA₃' rfl
      set c₃ := { c₁ with nreg := regB c₁.nmem (addrL e) c₁.nreg } with hc₃
      obtain ⟨a1⟩ := addrL_val c₁.nmem c₁.nreg e hK₁.2.2.2.2.2.1
        hK₁.2.2.2.2.2.2
      have o3 : agreesOn q c₃ c, ¬ SlotW q := by grind [addrL_other]
      have eA : c₃.nreg sA = c.nreg (sw 300) + 7 * c.nreg e + 3 := by
        grind
      have eN : c₃.nreg sN = c.nmem (c.nreg (sw 300) + 7 * c.nreg e + 2) := by
        grind
      refine IRS.ite (fun hlt' => ?_) fun hlt' => ?_
      · rw [o3 k hk, eN] at hlt'
        refine (IRS.block (labL k) hI₃ (auto labL_ok _ _ k)).mono
          (by simp [labL]) ?_
        rintro _ rfl
        grind [slotVal, labL_other, labL_val]
      · rw [o3 k hk, eN] at hlt'
        refine IRS.skip hI₃ ⟨?_, o3, rfl⟩
        show regB c₁.nmem (addrL e) c₁.nreg sV = v
        rw [regB_other _ _ _ fun i hi => by
          simp only [addrL, List.mem_cons, List.not_mem_nil, or_false] at hi
          grind [dstI], v1, hv]
        grind [slotVal]
    · refine IRS.skip hI₁ ⟨?_, o1, rfl⟩
      grind [slotVal]
  · rintro c₂ hI₂ hA₂ hA₂' ⟨v2⟩
    have eA2 : c₂.nreg ALLOC = c.nreg ALLOC := by grind
    refine (put1_irs hI₂ (hK.fix hI₂) (by omega)).mono le_rfl ?_
    grind

/-! ## The twelve slots -/

/-- A list of slots. -/
def slotsOf : List (ℕ × ℕ) → Stmt
  | [] => .skip
  | p :: l => slotS p.1 p.2 ;; slotsOf l

/-- The slots of the label shot: the entries `eR0, eR1, eR2`, the places `0 … 3`. -/
def slotPairs : List (ℕ × ℕ) :=
  [(eR0, K0), (eR0, K1), (eR0, K2), (eR0, K3), (eR1, K0), (eR1, K1), (eR1, K2), (eR1, K3),
    (eR2, K0), (eR2, K1), (eR2, K2), (eR2, K3)]

/-- **A list of slots**: the values in order at the allocator. -/
theorem slots_irs : ∀ (l : List (ℕ × ℕ)) {c : Config}, IInv W c₀ c → Consts c₀ →
    (∀ p ∈ l, ¬ SlotW p.1 ∧ ¬ SlotW p.2 ∧ p.1 ≠ ALLOC ∧ p.2 ≠ ALLOC ∧ c.nreg p.2 ≤ 3) →
    c.nreg (sw 300) + 7 * c.nreg (sw 301) ≤ c.nreg ALLOC → c.nreg gL < c.nreg ALLOC →
    c.nreg ALLOC + slotK * l.length ≤ W →
    IRS P W c₀ (slotsOf l) c (slotK * l.length) fun c' =>
      c'.nreg ALLOC = c.nreg ALLOC + l.length ∧
      (agreesOn r c' c, ¬ SlotW r → r ≠ ALLOC) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      ∀ i, i < l.length → c'.nmem (c.nreg ALLOC + i) =
        slotVal c.nmem (c.nreg (sw 300)) (c.nreg (sw 301)) (c.nmem (c.nreg gL))
          (c.nreg (l.getD i (0, 0)).1) (c.nreg (l.getD i (0, 0)).2)
  | [], c, hI, _, _, _, _, _ => auto IRS.skip
  | p :: l, c, hI, hK, hl, hAL, hgL, hroom => by
    obtain ⟨he, hk, -, -, hk3⟩ := hl p List.mem_cons_self
    have hAW : c.nreg ALLOC ≤ W := hI.hw.1 _
    simp only [List.length_cons] at hroom ⊢
    refine (IRS.seq (K₂ := slotK * l.length)
      (auto slot_irs hI hK he hk hk3 _ (by nlinarith)) ?_).mono (by grind)
      fun _ h => h
    rintro c₁ hI₁ hA₁ hA₁' ⟨e1, o1, m1⟩
    have r300 : c₁.nreg (sw 300) = c.nreg (sw 300) :=
      by grind
    have r301 : c₁.nreg (sw 301) = c.nreg (sw 301) :=
      by grind
    have rgL : c₁.nreg gL = c.nreg gL := by grind
    have hmlow : sameBelow (c.nreg ALLOC) c₁.nmem c.nmem := fun a ha => by
      rw [m1]; grind
    have hl' : ∀ q ∈ l, ¬ SlotW q.1 ∧ ¬ SlotW q.2 ∧ q.1 ≠ ALLOC ∧ q.2 ≠ ALLOC ∧
        c₁.nreg q.2 ≤ 3 := by grind
    refine (auto slots_irs l).mono le_rfl ?_
    rintro c' ⟨f1, f2, f3, f4⟩
    refine ⟨by omega, by grind,
      by grind, fun i hi => ?_⟩
    rcases i with _ | i
    · rwd [f3, m1]
      grind
    · rwd [show c.nreg ALLOC + (i + 1) = c₁.nreg ALLOC + i by omega, f4,
        r300, r301, rgL, hmlow _ hgL]
      grind [slotVal]
