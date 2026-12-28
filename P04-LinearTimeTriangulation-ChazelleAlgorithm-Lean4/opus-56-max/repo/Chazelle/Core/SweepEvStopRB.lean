module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopRA

/-!
# The sweep (WP-D), stage 2: the first hits of the models of `C₁` and `C₂` (RAM, part 1)

`ResOK`: a saved candidate (flag `F`, position `F + 1, F + 2`, abscissa record `F + 3 … F + 6`)
of the first hit of a chain on the ray from `a`: a point of the chain or of the box at a positive
parameter, which (under the condition `Good`) is the first hit.  `save F`: save the accumulator
`accA` of a local hit (`save_irs`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepPrim
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {C : Chain} {a : Point} {σ : ℝ} {G : Prop} {F : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- **A saved candidate of the first hit** of `C` on the ray from `a` in the direction `σ`. -/
def ResOK (P : Polygon) (C : Chain) (a : Point) (σ : ℝ) (Good : Prop) (F : ℕ) (c : Config) :
    Prop :=
  c.nreg F ≤ 1 ∧
    (c.nreg F = 1 → ∃ τ, 0 < τ ∧ C.OnCB (rayPt a σ τ) ∧ c.nreg (F + 1) < C.model.W.n ∧
      C.model.ProperPos P.sheared P.n ⟨c.nreg (F + 1), c.nreg (F + 2)⟩ ∧
      C.model.pos P.sheared ⟨c.nreg (F + 1), c.nreg (F + 2)⟩ = rayPt a σ τ ∧
      AbsRec P c (F + 3) (rayPt a σ τ).1 C.radius ∧ (Good → τ = C.hitParam a σ)) ∧
    (Good → c.nreg F = 1)

/-- A saved candidate survives a step keeping its registers. -/
theorem ResOK.transport {c c' : Config}
    (h : ResOK P C a σ G F c) (hr : ∀ i, i < 7 → c'.nreg (F + i) = c.nreg (F + i)) :
    ResOK P C a σ G F c' := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 : c'.nreg F = c.nreg F := auto hr 0
  refine ⟨by omega, fun hf => ?_, by grind⟩
  rw [e0] at hf
  obtain ⟨τ, a1, a2, a3, a4, a5, a6, a7⟩ := h2 hf
  rwd [hr, hr]
  exact ⟨τ, a1, a2, a3, a4, a5, auto absRec_transport, a7⟩

/-- The empty result. -/
def noRes (F : ℕ) : Stmt := .instr (.constN F 0)

/-- **Save the accumulator** into `F … F + 6`. -/
def saveL (F : ℕ) : List Instr :=
  [.copyN F accA, .copyN (F + 1) (accA + 1), .copyN (F + 2) (accA + 2), .copyN (F + 3) (accA + 4),
    .copyN (F + 4) (accA + 5), .copyN (F + 5) (accA + 6), .copyN (F + 6) (accA + 7)]

theorem save_val (m f : ℕ → ℕ) (hF : 244000 ≤ F ∧ F + 6 < 250000) :
    regB m (saveL F) f F = f accA ∧ regB m (saveL F) f (F + 1) = f (accA + 1) ∧
    regB m (saveL F) f (F + 2) = f (accA + 2) ∧ regB m (saveL F) f (F + 3) = f (accA + 4) ∧
    regB m (saveL F) f (F + 4) = f (accA + 5) ∧ regB m (saveL F) f (F + 5) = f (accA + 6) ∧
    regB m (saveL F) f (F + 6) = f (accA + 7) ∧
    (∀ q, (q < F ∨ F + 6 < q) → regB m (saveL F) f q = f q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩ <;>
    simp only [saveL, regB, regI, upd, show accA = 242000 from rfl] <;>
    grind

/-- **Saving a local hit**: a candidate of the first hit. -/
theorem save_irs (hI : IInv W c₀ c) (hF : 244000 ≤ F ∧ F + 6 < 250000)
 {L : Set ℝ}
    (hacc : AccOK P accA (fun _ => C) C.radius a σ L c)
    (hL : ∀ τ ∈ L, 0 < τ ∧ C.OnCB (rayPt a σ τ))
    (hG : G → C.FreeAt a σ ∧ C.hitParam a σ ∈ L) (ha : G → a.2 ≤ C.top.2)
    (hσ : σ = 1 ∨ σ = -1) :
    IRS P W c₀ (block (saveL F)) c 7 (fun c' => ResOK P C a σ G F c' ∧
      (agreesOn q c' c, (q < F ∨ F + 6 < q)) ∧ c'.nmem = c.nmem) := by
  refine (IRS.block _ hI (by
      simp only [saveL, okB, okI]
      grind)).mono (by simp [saveL]) ?_
  rintro c' hc'
  obtain ⟨v0, v1, v2, v3, v4⟩ := save_val c.nmem c.nreg hF
  have e : ∀ q v, regB c.nmem (saveL F) c.nreg q = v → c'.nreg q = v := fun q v h => by
    rw [hc']; omega
  refine ⟨?_, by grind, by grind⟩
  obtain ⟨hf1, hf0, hf⟩ := hacc
  refine ⟨by grind, fun h1 => ?_, fun hg => ?_⟩
  · rw [auto e] at h1
    obtain ⟨τ, hτ, hmin, -, hpp, hen, hpos, hrec⟩ := hf h1
    obtain ⟨hτ0, hon⟩ := hL τ hτ
    refine ⟨τ, hτ0, hon, by grind, by grind,
      by grind, ?_, fun hg => ?_⟩
    · refine absRec_transport hrec (auto e) ?_ ?_ ?_
      all_goals grind
    · obtain ⟨hfree, hmem⟩ := hG hg
      exact auto lh_min hσ (ha hg)
  grind
