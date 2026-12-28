module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopFin3
public import Chazelle.Core.SweepEvStopM3
public import Chazelle.Core.SweepEvStopM4

/-!
# The sweep (WP-D), stage 2, the finish of a stop origin: the parent (RAM)

`slfParS ps`: the parent `oPar` of the stop chord: `k + 1` for a wall code, else the parent scan
`ps` (`ParTask`) from the arrival position `(pE2, pH2)` of the origin in the walk of `C₂`
(`parent_key_iff`).  Post: the parent facts of `AuxOK` (`SlfParOK`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo Sweep SweepStop

@[expose] public section

variable {kind k b p h par κp : ℕ}

/-- **The parent step.** -/
def slfParS (ps : Stmt) : Stmt :=
  .ifLtN oKd K1 ps (.ifLtN K1 oKd ps (block [.addN oPar oKk K1]))

/-- The parent facts of `AuxOK`. -/
def SlfParOK (P : Polygon) (J : Merge.Junction) (N₂ : NF) (e : Set Point) (par : ℕ) : Prop :=
  par ≤ N₂.nChords ∧
    (∀ c ∈ N₂.F J.right.model P.sheared, e ⊆ c →
      0 < par ∧ (N₂.chord (par - 1)).toSet J.right.model P.sheared = c) ∧
    (0 < par → e ⊆ (N₂.chord (par - 1)).toSet J.right.model P.sheared)

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

section
variable (hP : J.P.Simple) (hN : J.right.model.IsNF P.sheared N₂)
include hP hN

/-- **The parent facts from the parent scan.** -/
theorem slfParOK_scan
    (hD : OrgD P J N₂ kind k b) (h1 : kind ≠ 1)
    (hA : Arrival J.right.model.W (J.stOrig P.sheared N₂ kind k b) (-dirOf b) p
      (J.right.model.param P.sheared ⟨p, h⟩))
    (hle : par ≤ N₂.nChords)
    (hpos : 0 < par → J.right.model.key P.sheared (endPos N₂ (par - 1) (1 - b)) =
      J.right.model.key P.sheared ⟨p, h⟩)
    (hzero : par = 0 → ∀ i, i < N₂.nChords → J.right.model.key P.sheared
      (endPos N₂ i (1 - b)) ≠ J.right.model.key P.sheared ⟨p, h⟩) :
    SlfParOK P J N₂ (J.stopSet P.sheared N₂ kind k b) par := by
  obtain ⟨-, -, -, haR, -⟩ := stOrig_facts hP hN hD.ok
  have hiff := fun i (hi : i < N₂.nChords) =>
    parent_key_iff hP hN (haR h1) hD.ok.2.1 hD.free hA hi
  rw [stopSet_eq]
  have hsub : 0 < par → J.whole.shoot (J.stOrig P.sheared N₂ kind k b) (dirOf b) ⊆
      (N₂.chord (par - 1)).toSet J.right.model P.sheared := by grind
  refine ⟨hle, fun cc hcc hec => ?_, hsub⟩
  obtain ⟨i, hi, rfl⟩ := chord_of_mem hcc
  have hp : 0 < par := by
    grind
  refine ⟨hp, ?_⟩
  have e := stopSet_eq J P.sheared N₂ kind k b
  exact parent_eq hP hN hD (auto chord_mem) hcc (e ▸ hsub hp) (e ▸ hec)

/-- **The parent facts of a wall code.** -/
theorem slfParOK_wall
    (hD : OrgD P J N₂ 1 k b) :
    SlfParOK P J N₂ (J.stopSet P.sheared N₂ 1 k b) (k + 1) := by
  have hw := auto parent_wall
  unfold SlfParOK
  exact ⟨(hD.ok.2.2.1 rfl).1, fun cc hcc hec => ⟨Nat.succ_pos _, auto parent_eq hP hN hD (chord_mem ((hD.ok.2.2.1 rfl).1))⟩,
    fun _ => hw⟩

end

/-- **The parent step.** -/
theorem slfPar_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c) {ps : Stmt}
 (hps : ∀ c, IInv W c₀ c → c.nreg pE2 < J.right.model.W.n →
      J.right.model.ProperPos P.sheared P.n ⟨c.nreg pE2, c.nreg pH2⟩ →
      (c.nreg pH2 = 0 → 6 ≤ c.nreg pE2) → c.nreg oB ≤ 1 →
      c.nreg ALLOC + κp * (N₂.nChords + 1) ≤ W →
      IRS P W c₀ ps c (κp * (N₂.nChords + 1)) (ParOut P J N₂ c))
    (hD : OrgD P J N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB))
    (hpre : c.nreg oKd ≠ 1 → c.nreg pE2 < J.right.model.W.n ∧
      J.right.model.ProperPos P.sheared P.n ⟨c.nreg pE2, c.nreg pH2⟩ ∧
      Arrival J.right.model.W (J.stOrig P.sheared N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB))
        (-dirOf (c.nreg oB)) (c.nreg pE2)
        (J.right.model.param P.sheared ⟨c.nreg pE2, c.nreg pH2⟩))
    (hroom : c.nreg oKd ≠ 1 → c.nreg ALLOC + κp * (N₂.nChords + 1) ≤ W) :
    IRS P W c₀ (slfParS ps) c (if c.nreg oKd = 1 then 5 else κp * (N₂.nChords + 1) + 4)
      (fun c' => SlfParOK P J N₂ (J.stopSet P.sheared N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB))
        (c'.nreg oPar) ∧ SlfFr ParR c c') := by
  have hP := E.hP
  have hN := E.hNF₂
  obtain ⟨k0, k1, -⟩ := E.hK.fix hI
  have scan : c.nreg oKd ≠ 1 → IRS P W c₀ ps c (κp * (N₂.nChords + 1))
      (fun c' => SlfParOK P J N₂ (J.stopSet P.sheared N₂ (c.nreg oKd) (c.nreg oKk) (c.nreg oB))
        (c'.nreg oPar) ∧ SlfFr ParR c c') := by
    intro h1
    obtain ⟨he, hpp, hA⟩ := hpre h1
    obtain ⟨-, -, hy, -⟩ := stOrig_facts hP hN hD.ok
    refine (hps c hI he hpp (fun h0 =>
        h6_of_abs J.right P.sheared (x := ⟨c.nreg pE2, c.nreg pH2⟩) (by
          rw [pos_eq_sidePt', hA.2.2.2.1, radius_right]; omega) h0) hD.ok.2.1 (hroom h1)).mono le_rfl ?_
    grind [SlfFr, slfParOK_scan, ParOut]
  unfold slfParS
  by_cases h0 : c.nreg oKd < c.nreg K1
  · rwd [ite_eq_right]
    exact auto (IRS.ifT h0 (auto scan)).mono
  · refine (IRS.ifF (K := if c.nreg oKd = 1 then 3 else κp * (N₂.nChords + 1) + 2) h0 ?_).mono
      (by grind) fun _ h => h
    by_cases h2 : c.nreg K1 < c.nreg oKd
    · rwd [ite_eq_right]
      exact IRS.ifT h2 (auto scan)
    · have hk : c.nreg oKd = 1 := by omega
      rw [ite_eq_left hk]
      have hkK := ((hk ▸ hD).ok.2.2.1 rfl).1
      have hTW := E.hTW
      refine IRS.ifF h2 ((IRS.block [.addN oPar oKk K1] hI
        ⟨⟨by grind, by omega⟩, trivial⟩).mono (by simp) ?_)
      rintro c' rfl
      have hv : regB c.nmem [.addN oPar oKk K1] c.nreg oPar = c.nreg oKk + 1 := by
        simp only [regB, regI, upd_same]; omega
      refine ⟨by grind [slfParOK_wall], fun r _ hr _ => ?_,
        ?_, by grind⟩
      · simp_regB
      · simp_regB
