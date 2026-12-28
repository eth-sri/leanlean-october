module

public import Chazelle.Programs.Steps
public import Chazelle.Core.SpecRam
public import Chazelle.Core.SignKernelRam
public import Chazelle.Core.NFLocateHost

/-!
# Shooting at a list of arcs with holes, part 3: frames with named registers

`FrameR B Wr c c' k` is `Frame B c c' k` refined inside the written bands: registers outside the
bands `B` are unchanged unless they satisfy `Wr` (the registers the procedure writes in the
caller's band).  It composes (`FrameR.trans`), weakens (`FrameR.mono`), and arises from register
frames (`FrameR.of_frameB`) and from frames of procedures in the bands `B` (`FrameR.of_frame`).
-/

namespace Chazelle.Core.ShotList

open SignK

@[expose] public section

variable {p : Prop} {B B' : Finset ℕ} {Wr Wr' : ℕ → Prop} {c c₁ c₂ c' : Config}
  {k₁ k₂ k k' h E bw d E' : ℕ} {m m' : ℕ → ℕ} {H : Host} {Q P : Polygon} {C : Chain}

/-- `if` with a false condition (a simp lemma for a discharger). -/
theorem ite_no {α : Type*} [Decidable p] (a b : α) (h : ¬ p) :
    (if p then a else b) = b := by grind

/-- `if` with a true condition (a simp lemma for a discharger). -/
theorem ite_yes {α : Type*} [Decidable p] (a b : α) (h : p) :
    (if p then a else b) = a := by grind

/-- Register reads through `upd` with symbolic registers: conditions decided by `omega`. -/
macro "rsimp" : tactic =>
  `(tactic| simp (disch := omega) only [Chazelle.upd, ite_no, ite_yes, ↓reduceIte,
    Chazelle.Programs.Config.nreg_mk, Chazelle.Programs.Config.nmem_mk])

/-- **A frame with named registers**: `Frame B` except that the registers satisfying `Wr` may
also change. -/
def FrameR (B : Finset ℕ) (Wr : ℕ → Prop) (c c' : Config) (k : ℕ) : Prop :=
  (agreesOn r c' c, bandOf r ∉ B → r ≠ ALLOC → ¬ Wr r) ∧
    (∀ r, bandOf r ∉ B → ¬ Wr r → c'.rreg r = c.rreg r) ∧
    sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
    sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧
    c'.output = c.output ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k

theorem FrameR.refl (B : Finset ℕ) (Wr : ℕ → Prop) (c : Config) : FrameR B Wr c c 0 :=
  ⟨by omega, by grind, by omega, by grind, rfl, le_rfl, by omega⟩

theorem FrameR.trans
    (h₁ : FrameR B Wr c c₁ k₁) (h₂ : FrameR B Wr c₁ c₂ k₂) : FrameR B Wr c c₂ (k₁ + k₂) := by
  grind [FrameR]

theorem FrameR.mono
    (h : FrameR B Wr c c' k) (hB : B ⊆ B') (hW : ∀ r, Wr r → Wr' r) (hk : k ≤ k') :
    FrameR B' Wr' c c' k' := by
  grind [FrameR]

/-- A register frame gives a named frame. -/
theorem FrameR.of_frameB {Bw : ℕ → Bool}
    (h : FrameB Bw c c') (hB : ∀ r, Bw r = true → Wr r ∨ bandOf r ∈ B) (hA : Bw ALLOC = false)
    (k : ℕ) : FrameR B Wr c c' k := by
  grind [FrameR]

/-- A frame of the bands `B` is a named frame. -/
theorem FrameR.of_frame
    (h : Frame B c c' k) : FrameR B Wr c c' k := by
  grind [FrameR]

/-! ## Descriptors below a bound survive memory changes above it -/

/-- A host layout below `E` survives a change of the memory at or above `E`. -/
theorem hostAt_agree (hH : HostAt m h H)
    (hE : h + 3 * H.length + 4 ≤ E) (he : sameBelow E m' m) : HostAt m' h H := by
  grind [HostAt]

/-- **A copied chain descriptor** (host layout below `E`, the five words copied to `d`). -/
theorem chainDescAt_copy
    (hC : ChainDescAt m bw Q H C) (hE : m bw + 3 * H.length + 4 ≤ E)
    (he : sameBelow E m' m) (hc : ∀ j, j < 5 → m' (d + j) = m (bw + j)) :
    ChainDescAt m' d Q H C := by
  obtain_h0
  grind [hostAt_agree]

/-- **A well-formed copy of a chain descriptor.** -/
theorem chainWF_copy
    (hwf : ChainWF P E m bw) (hC : ChainDescAt m bw P.sheared H C)
    (he : sameBelow E m' m) (hc : ∀ j, j < 5 → m' (d + j) = m (bw + j))
    (hd : d + 5 ≤ E') (hEE : E ≤ E') : ChainWF P E' m' d := by
  obtain_hl
  subst_hHH
  grind
