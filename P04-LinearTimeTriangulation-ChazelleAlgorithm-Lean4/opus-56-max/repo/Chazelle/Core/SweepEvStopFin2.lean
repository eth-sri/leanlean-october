module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopTasks3

/-!
# The sweep (WP-D), stage 2, the finish of a stop origin: storing a list of registers (RAM)

`slfStSeq x vs`: store the registers `vs` at consecutive addresses from the address register `x`
(which is advanced); `slfStSeq_irs`.
-/

namespace Chazelle.Core.SweepEv

open Machine Machine.Stmt Programs SweepIo SweepRam

@[expose] public section

/-- Store the registers `vs` at `x, x + 1, …`. -/
def slfStSeq (x : ℕ) : List ℕ → Stmt
  | [] => .skip
  | v :: vs => .instr (.storeN x v) ;; block [.addN x x K1] ;; slfStSeq x vs

variable {P : Polygon} {W : ℕ} {c₀ : Config}

/-- **Storing a list of registers.** -/
theorem slfStSeq_irs {x : ℕ} (hx : IScr x) (hK1x : K1 ≠ x) : ∀ (vs : List ℕ) {c : Config},
    IInv W c₀ c → c.nreg K1 = 1 → (∀ v ∈ vs, v ≠ x) → c₀.nreg ALLOC ≤ c.nreg x →
    c.nreg x + vs.length ≤ W →
    IRS P W c₀ (slfStSeq x vs) c (2 * vs.length) fun c' =>
      (∀ i, i < vs.length → c'.nmem (c.nreg x + i) = c.nreg (vs.getD i 0)) ∧
      (∀ a, (a < c.nreg x ∨ c.nreg x + vs.length ≤ a) → c'.nmem a = c.nmem a) ∧
      keeps c' c [x] ∧ c'.nreg x = c.nreg x + vs.length
  | [], c, hI, _, _, _, _ => auto IRS.skip
  | v :: vs, c, hI, hk1, hvx, hA, hW => by
    have hvs : ∀ w ∈ vs, w ≠ x := by grind
    simp only [List.length_cons] at hW ⊢
    refine IRS.mono (K := 1 + (1 + 2 * vs.length)) (IRS.seq (IRS.store hI hA) ?_) (by omega)
      fun _ h => h
    rintro c₁ hI₁ - - rfl
    refine IRS.seq (IRS.block [.addN x x K1] hI₁
      ⟨⟨hx, by grind⟩, trivial⟩) ?_
    rintro c₂ hI₂ - - hc2
    have r2x : c₂.nreg x = c.nreg x + 1 := by
      rw [hc2]; simp only [regB, regI, upd_same]; omega
    have r2o : keeps c₂ c [x] := fun r hr => by
      rw [hc2]; simp only [regB, regI]; grind
    have m2 : c₂.nmem = upd c.nmem (c.nreg x) (c.nreg v) := by grind
    refine (auto slfStSeq_irs hx hK1x vs).mono le_rfl ?_
    rintro c' ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun a ha => ?_, by grind, by
      omega⟩
    · rcases i with _ | j
      · rwd [h2, m2]
        simp
      · have := auto h1 j
        have hmem : vs.getD j 0 ∈ vs := by
          grind
        rw [r2x, r2o _ (hvs _ hmem)] at this
        grind
    · rwd [h2, m2, upd_other]

/-! ## Emitting a raw record -/

/-- The finish registers: the offset bits `slfO … slfO + 7`, the anchor flag, the label count and
labels, the address register. -/
def slfO : ℕ := sw 4054
def slfA : ℕ := sw 4062
def slfN : ℕ := sw 4063
def slfL0 : ℕ := sw 4065
def slfL1 : ℕ := sw 4066
def slfX : ℕ := sw 4100

attribute [grind =] slfO slfA slfN slfL0 slfL1 slfX

/-- The address of the next raw record. -/
def slfAddrL : List Instr :=
  [.copyN slfX gRB, .addN slfX slfX gRC, .addN slfX slfX gRC, .addN slfX slfX gRC,
    .addN slfX slfX gRC, .addN slfX slfX gRC, .addN slfX slfX gRC, .addN slfX slfX gRC,
    .addN slfX slfX gRC, .addN slfX slfX gRC, .addN slfX slfX gRC, .addN slfX slfX gRC]

/-- The words of a raw record: position, leaving code, code, auxiliary data. -/
def slfWords (pe ph dc : ℕ) : List ℕ := [pe, ph, dc, oKd, oKk, oB, slfA, slfN, slfL0, slfL1, oPar]

/-- **Emit a raw record** `(pe, ph, dc, …)` at `gRB + 11 gRC` and count it. -/
def slfEmit (pe ph dc : ℕ) : Stmt :=
  block slfAddrL ;; slfStSeq slfX (slfWords pe ph dc) ;; block [.addN gRC gRC K1]

theorem slfAddrL_val (m f : ℕ → ℕ) :
    regB m slfAddrL f slfX = f gRB + 11 * f gRC ∧ ∀ q, q ≠ slfX → regB m slfAddrL f q = f q := by
  refine ⟨?_, fun q hq => regB_other _ _ _ fun i hi => by
    simp only [slfAddrL, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dstI] <;> exact by omega⟩
  simp only [slfAddrL, regB, regI, upd_same, upd_other _ _ _ (show gRC ≠ slfX by grind)]
  ring

/-- **Emitting a raw record.** -/
theorem slfEmit_irs {pe ph dc : ℕ} (hpe : pe ≠ slfX) (hph : ph ≠ slfX) (hdc : dc ≠ slfX)
    {c : Config} (hI : IInv W c₀ c) (hk1 : c.nreg K1 = 1) (hA : c₀.nreg ALLOC ≤ c.nreg gRB)
    (hW : c.nreg gRB + 11 * (c.nreg gRC + 1) ≤ W) :
    IRS P W c₀ (slfEmit pe ph dc) c (12 + 2 * 11 + 1) (fun c' =>
      (∀ i, i < 11 → c'.nmem (c.nreg gRB + 11 * c.nreg gRC + i) =
        c.nreg ((slfWords pe ph dc).getD i 0)) ∧
      (∀ a, (a < c.nreg gRB + 11 * c.nreg gRC ∨ c.nreg gRB + 11 * c.nreg gRC + 11 ≤ a) →
        c'.nmem a = c.nmem a) ∧
      c'.nreg gRC = c.nreg gRC + 1 ∧ keeps c' c [slfX, gRC]) := by
  obtain ⟨va⟩ := slfAddrL_val c.nmem c.nreg
  refine IRS.seq (K₂ := 2 * 11 + 1) (IRS.block slfAddrL hI (by
      simp only [slfAddrL, okB, okI, regI, upd_same, upd_other _ _ _ (show gRC ≠ slfX by grind)]
      grind)) ?_
  rintro c₁ hI₁ - - hc1
  have a1 : c₁.nreg slfX = c.nreg gRB + 11 * c.nreg gRC := by rw [hc1]; omega
  have o1 : keeps c₁ c [slfX] := fun q hq => by rw [hc1]; grind
  have hws : ∀ v ∈ slfWords pe ph dc, v ≠ slfX := by
    intro v hv
    simp only [slfWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    grind
  refine IRS.seq (auto slfStSeq_irs _ _ (slfWords pe ph dc) hI₁
    _ hws _
    (by rw [a1]; simp only [slfWords, List.length_cons, List.length_nil]; omega)) ?_
  rintro c₂ hI₂ - - ⟨s1, s2, s3⟩
  have c2C : c₂.nreg gRC = c.nreg gRC := by grind
  have c2K : c₂.nreg K1 = 1 := by grind
  refine (IRS.block [.addN gRC gRC K1] hI₂ ⟨⟨by grind, by omega⟩, trivial⟩).mono
    (by simp) ?_
  rintro c₃ hc3
  have m3 : c₃.nmem = c₂.nmem := by grind
  simp only [slfWords, List.length_cons, List.length_nil] at s1 s2
  refine ⟨fun i hi => ?_, fun a ha => ?_, ?_, fun r hr1 hr2 => ?_⟩
  · rw [m3, ← a1, s1 i hi, o1 _ ?_]
    · rfl
    · exact hws _ (show (slfWords pe ph dc).getD i 0 ∈ slfWords pe ph dc by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [slfWords]; omega)]
          grind)
  · rw [m3, s2 a (by rw [a1]; omega), show c₁.nmem = c.nmem by grind]
  · rw [hc3]; simp only [regB, regI, upd_same]; rw [c2C, c2K]
  · rw [hc3]; simp only [regB, regI]; grind
