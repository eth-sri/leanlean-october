module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoCand1TabSpec
public import Chazelle.Core.SweepIoCand1E
public import Chazelle.Core.SweepIoCand1G

/-!
# The sweep RAM (WP-D), answers: the table step of a side-1 query

`tabB`: the block `tabL` loads the endpoint-table entry `j = qJ` (three words `(f, e, h)` at
`sw 302 + 3 j`) into `tbF, tbE, tbH` (scratch `sw 4820 … 4824`) and the tag `2` into `tbT`; if
`f ≥ 1` (so `f = 1`), the position `(e, h)` of the walk of `C` (descriptor `sw 2`) is offered to the
accumulator `accA` (`offer_irs`).  By `TabOK` (from `AEnv.hout`) the offered point is the first hit
of `C`; with `f = 0` the first hit of `C` is that of `C₂`.

**`tabStep : TabStepSpec`**.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt SweepRam
open Chazelle.Visibility (rayPt)

@[expose] public section

/-- The address register of the table step. -/
def tbA : ℕ := sw 4820
/-- The flag of the table entry. -/
def tbF : ℕ := sw 4821
/-- The walk edge of the table entry. -/
def tbE : ℕ := sw 4822
/-- The height code of the table entry. -/
def tbH : ℕ := sw 4823
/-- The tag `2` (the walk of `C`). -/
def tbT : ℕ := sw 4824

/-- The loads of the table entry `qJ`. -/
def tabL : List Instr :=
  [.copyN tbA (sw 302), .addN tbA tbA qJ, .addN tbA tbA qJ, .addN tbA tbA qJ, .loadN tbF tbA,
    .addN tbA tbA K1, .loadN tbE tbA, .addN tbA tbA K1, .loadN tbH tbA, .constN tbT 2]

/-- **The table step.** -/
def tabB : Stmt := block tabL ;; .ifLtN tbF K1 .skip (offer accA (sw 2) tbE tbH tbT qD)

/-- The cost of the table step. -/
def tabK : ℕ := offerK + 20

attribute [grind =] tbA tbF tbE tbH tbT tabK

section
variable (m f : ℕ → ℕ) (hk : f K1 = 1)
include hk

theorem tabL_val :
    regB m tabL f tbA = f (sw 302) + 3 * f qJ + 2 ∧
      regB m tabL f tbF = m (f (sw 302) + 3 * f qJ) ∧
      regB m tabL f tbE = m (f (sw 302) + 3 * f qJ + 1) ∧
      regB m tabL f tbH = m (f (sw 302) + 3 * f qJ + 2) ∧
      regB m tabL f tbT = 2 ∧
      ∀ q, (q < tbA ∨ tbT < q) → regB m tabL f q = f q := by
  simp only [tabL, regB, regI, upd, tbA, tbF, tbE, tbH, tbT, sw, qJ, K1]
  grind

theorem tabL_ok {W : ℕ}
    (hW : f (sw 302) + 3 * f qJ + 2 ≤ W) : okB W m tabL f := by
  simp only [tabL, okB, okI, regI, upd, tbA, tbF, tbE, tbH, tbT, qJ, K1, sw]
  grind

end

set_option maxHeartbeats 4000000 in
/-- **The table step of a regular endpoint query of side `1`.** -/
theorem tabStep : TabStepSpec := by
  refine ⟨tabB, tabK, ?_⟩
  intro P W X Ok J H N₁ N₂ E c₀ c L z hA hI hj hz hd hzR hzs hzt hacc hroom
  have k1 := (hA.hK.fix hI).2.1
  set j := c.nreg qJ with hjdef
  set σ := dirOf (c.nreg qD) with hσdef
  have_hσ_3
  have hB : c.nreg (sw 302) = rd c₀ bSweep 302 := auto hI.hin
  have htw := hA.htabw
  have hAl := hI.hA
  have hroom' : c.nreg ALLOC + offerK + 20 ≤ W := by grind
  have hmem : ∀ i, i ≤ 2 → c.nmem (c.nreg (sw 302) + 3 * c.nreg qJ + i) =
      c₀.nmem (rd c₀ bSweep 302 + 3 * j + i) := by
    intro i hi
    rw [hB]
    exact auto hI.hm
  -- the facts of the table entry
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hTab, hFl⟩ := hA.hout
  have hT := auto hTab j
  obtain ⟨hf1, hPW⟩ := hFl j hj
  obtain ⟨hτ0⟩ := auto hit_onCB J.whole (J.whole.snd_le_top_of_mem_set (J.right_set_subset hzR))
  -- the loads
  refine IRS.seq (K₁ := 10) (K₂ := offerK + 2) (IRS.block tabL hI (auto tabL_ok)) ?_ |>.mono
    (by grind) fun _ h => h
  rintro c₁ hI₁ - - hc1
  obtain ⟨-, vF, vE, vH, vT, vo⟩ := tabL_val c.nmem c.nreg k1
  have o1 : agreesOn q c₁ c, (q < tbA ∨ tbT < q) := fun q hq => by
    rw [hc1]; grind
  have_m1
  have f1 : c₁.nreg tbF = c₀.nmem (rd c₀ bSweep 302 + 3 * j) := by
    rw [hc1]; simp only; rw [vF]; simpa using auto hmem 0
  have e1 : c₁.nreg tbE = c₀.nmem (rd c₀ bSweep 302 + 3 * j + 1) := by
    rw [hc1]; simp only; rw [vE]; exact auto hmem 1
  have h1 : c₁.nreg tbH = c₀.nmem (rd c₀ bSweep 302 + 3 * j + 2) := by
    rw [hc1]; simp only; rw [vH]; exact auto hmem 2
  have t1 : c₁.nreg tbT = 2 := by rw [hc1]; omega
  have a1 : c₁.nreg ALLOC = c.nreg ALLOC := by grind
  have qD1 : c₁.nreg qD = c.nreg qD := by grind
  have acc1 : AccOK P accA (J.ModB (c.nreg bL) (c.nreg bR)) J.whole.radius z σ L c₁ :=
    auto hacc.transport
  have fr1 : agreesOn r c₁ c, ¬ (sw 4000 ≤ r ∧ r < sw 5000) := by grind
  refine IRS.ite (fun hlt => ?_) fun hge => ?_
  · -- no entry: the first hit of `C` is that of `C₂`
    have hT2 := hT.2
    unfold Sweep.tabOf at hT2
    rw [auto ite_eq_right, hz, hd] at hT2
    refine IRS.skip hI₁ ⟨⟨L, acc1, subset_rfl, by grind, Or.inr hT2⟩,
      by grind, by omega, by grind⟩
  · -- an entry: offer the first hit of `C`
    obtain ⟨hPe, hPp, -⟩ := auto hPW
    have hT2 := hT.2
    unfold Sweep.tabOf at hT2
    rw [auto ite_eq_left] at hT2
    obtain ⟨-, hpt, -⟩ := hT2
    rw [hz, hd] at hpt
    have hM2 : J.ModB (c.nreg bL) (c.nreg bR) (c₁.nreg tbT) = J.whole := by
      grind [Merge.Junction.ModB]
    refine (offer_irs
      (Mod := J.ModB (c.nreg bL) (c.nreg bR)) (L := L) hI₁ hA.hK hA.hG (by have := hA.hWh; grind)
      (by grind)
      (by grind)
      (by grind)
      (by grind) (by omega)
      (by rw [hM2]; exact AEnv.ctxW hA hI₁) (by grind)
      (by grind) (by grind)
      (by rwa [hM2, e1, h1, qD1]) (Cand1.abs_lt_whole hzR).2
      (by omega)).mono le_rfl ?_
    rintro c' ⟨hacc', hk⟩
    rw [qD1] at hacc'
    refine ⟨⟨insert (J.whole.hitParam z σ) L, hacc', Set.subset_insert _ _, by grind⟩, fun r hr0 hr1 hr2 hr3 hr4 => ?_, by grind⟩
    all_goals grind
