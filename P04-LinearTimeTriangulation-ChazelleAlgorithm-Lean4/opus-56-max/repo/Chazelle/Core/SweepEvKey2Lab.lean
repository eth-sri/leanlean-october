module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvKey2Sel

/-!
# The sweep (WP-D), stage 3: the next key (task K), the labels of a skipped stop

`stopLab`: the labels of the auxiliary record of the stop `sP` (if it is anchored) are appended
to the label list under construction `(kqN, kqL)`, and the flag `kqA` is raised:
`stopLab_irs` (the labels appended are `stopLabs`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam

@[expose] public section

/-! ## The program -/

/-- Append the labels of an anchored auxiliary record (`kqX` = its address). -/
def anchL : Stmt :=
  block [.constN kqA 1, .addN kqX kqX K1, .loadN kqY kqX] ;;
    .ifLtN K0 kqY
      (block [.addN kqX kqX K1, .loadN kqV kqX] ;; addLab kqN kqL kqV ;;
        .ifLtN K1 kqY (block [.addN kqX kqX K1, .loadN kqV kqX] ;; addLab kqN kqL kqV)
          .skip)
      .skip

/-- **The labels of the stop `sP`** (if its auxiliary record is anchored). -/
def stopLab : Stmt := block ldAuxL ;; kqIsOne kqV anchL

/-- The registers of the label step. -/
def KStR (q : ℕ) : Prop := q = kqA ∨ q = kqX ∨ q = kqV ∨ q = kqY ∨ LblR kqN kqL q

attribute [grind =] KStR

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem kqLblOf_eq {c c' : Config} {N L : ℕ} (h : agreesOn q c' c, LblR N L q) :
    c'.lblOf N L = c.lblOf N L := by
  unfold Config.lblOf
  rw [h N (Or.inl rfl)]
  apply List.map_congr_left
  grind

theorem kqAddLs_append (l a b : List ℕ) : addLs l (a ++ b) = addLs (addLs l a) b := by
  grind [addLs]

section
variable (hI : IInv W c₀ c)
include hI

theorem addLabK_irs (hK : Consts c) (hN : c.nreg kqN ≤ 4) (hW : 4 ≤ W) :
    IRS P W c₀ (addLab kqN kqL kqV) c 30 (fun c' => c'.nreg kqN ≤ 4 ∧
      c'.lblOf kqN kqL = addL (c.lblOf kqN kqL) (c.nreg kqV) ∧
      (agreesOn q c' c, ¬ LblR kqN kqL q) ∧ c'.nmem = c.nmem) :=
  auto addLab_irs hI hK _
    _
    _ (by kqr)

theorem anchHead_irs (hK1 : c.nreg K1 = 1) (hW : c.nreg kqX + 1 ≤ W) :
    IRS P W c₀ (block [.constN kqA 1, .addN kqX kqX K1, .loadN kqY kqX]) c 3 (fun c' =>
      c'.nreg kqA = 1 ∧ c'.nreg kqX = c.nreg kqX + 1 ∧ c'.nreg kqY = c.nmem (c.nreg kqX + 1) ∧
      keeps c' c [kqA, kqX, kqY] ∧ c'.nmem = c.nmem) := by
  simp only [sw, K1, kqX, Nat.reduceAdd] at hK1 hW
  refine (IRS.block _ hI ?_).mono le_rfl ?_
  · simp [okB, okI, regI, upd, kqX, kqA, kqY, K1, sw, IScr, hK1]
    omega
  · rintro c' rfl
    simp [regB, regI, upd, kqX, kqA, kqY, K1, sw, hK1]
    grind

/-- **The labels of an anchored record.** -/
theorem anchL_irs (hK₀ : Consts c₀) (hN : c.nreg kqN ≤ 4)
    (hW : c.nreg kqX + 3 ≤ W) (hW4 : 4 ≤ W) :
    IRS P W c₀ anchL c 75 (fun c' =>
      c'.nreg kqA = 1 ∧ c'.nreg kqN ≤ 4 ∧
      c'.lblOf kqN kqL = addLs (c.lblOf kqN kqL)
        ((List.range (min (c.nmem (c.nreg kqX + 1)) 2)).map fun t => c.nmem (c.nreg kqX + 2 + t)) ∧
      (agreesOn q c' c, ¬ KStR q) ∧ c'.nmem = c.nmem) := by
  refine IRS.seq (K₂ := 72) (auto anchHead_irs hI (hK₀.fix hI).2.1) ?_
  rintro c₁ hI₁ - - ⟨a1, a2, a3, a4, a5⟩
  have hK₁ := hK₀.fix hI₁
  have nL : ∀ q, LblR kqN kqL q → q ≠ kqA ∧ q ≠ kqX ∧ q ≠ kqY ∧ q ≠ kqV := by grind
  have lb1 : c₁.lblOf kqN kqL = c.lblOf kqN kqL := by grind [kqLblOf_eq]
  have eN1 : c₁.nreg kqN = c.nreg kqN := by grind
  set m := c.nmem with hm
  set x := c.nreg kqX with hx
  by_cases h0 : c₁.nreg K0 < c₁.nreg kqY
  · rw [hK₁.1, a3] at h0
    refine IRS.mono (K := 66 + 2) (IRS.ifT (by rw [hK₁.1, a3]; omega) ?_) (by norm_num)
      fun _ h => h
    refine IRS.seq (K₂ := 64) (auto ldNext_irs (Or.inl rfl) hI₁ hK₁.2.1) ?_
    rintro c₂ hI₂ - - ⟨b1, b2, b3⟩
    have hK₂ := hK₀.fix hI₂
    have eN2 : c₂.nreg kqN = c.nreg kqN := by grind
    have lb2 : c₂.lblOf kqN kqL = c.lblOf kqN kqL := (kqLblOf_eq (by grind)).trans lb1
    rw [a5, a2] at b2
    refine IRS.seq (K₂ := 34) (auto addLabK_irs) ?_
    rintro c₃ hI₃ - - ⟨d1, d2, d3⟩
    rw [lb2, b2] at d2
    have hK₃ := hK₀.fix hI₃
    have eY3 : c₃.nreg kqY = m (x + 1) := by
      grind
    have eX3 : c₃.nreg kqX = x + 2 := by grind
    have eA3 : c₃.nreg kqA = 1 := by
      grind
    have fr3 : agreesOn q c₃ c, ¬ KStR q := by grind
    by_cases h1 : c₃.nreg K1 < c₃.nreg kqY
    · rw [hK₃.2.1, eY3] at h1
      refine IRS.mono (IRS.ifT (by rw [hK₃.2.1, eY3]; omega) ?_) le_rfl
        fun _ h => h
      refine IRS.seq (K₂ := 30) (auto ldNext_irs (Or.inl rfl) hI₃ hK₃.2.1) ?_
      rintro c₄ hI₄ - - ⟨e1, e2, e3, e4⟩
      have lb4 : c₄.lblOf kqN kqL = c₃.lblOf kqN kqL := auto kqLblOf_eq
      have eN4 : c₄.nreg kqN = c₃.nreg kqN := by grind
      rw [show c₃.nmem = m by grind, eX3] at e2
      refine (addLabK_irs hI₄ (hK₀.fix hI₄) (by omega) hW4).mono le_rfl ?_
      rintro c' ⟨f1, f2, f3, f4⟩
      refine ⟨by grind, f1, ?_,
        fun q hq => ?_, by grind⟩
      · rw [f2, lb4, d2, e2, show min (m (x + 1)) 2 = 2 by omega]
        simp [addLs, List.range_succ]
      · rw [f3 q fun h => hq (Or.inr (Or.inr (Or.inr (Or.inr h)))),
          e3 q ((show ∀ q, ¬ KStR q → q ≠ kqA ∧ q ≠ kqX ∧ q ≠ kqY by grind) q hq).2.1 fun h => hq (Or.inr (Or.inr (Or.inl h))), fr3 q hq]
    · rw [hK₃.2.1, eY3] at h1
      refine IRS.mono (K := 0 + 2) (IRS.ifF (by rw [hK₃.2.1, eY3]; omega) (IRS.skip hI₃ rfl))
        (by norm_num) ?_
      grind [addLs]
  · rw [hK₁.1, a3] at h0
    refine IRS.mono (K := 0 + 2) (auto IRS.ifF _ (IRS.skip hI₁ rfl))
      (by norm_num) ?_
    grind [addLs]

/-- **The labels of the stop `sP`.** -/
theorem stopLab_irs (hK₀ : Consts c₀) (hN : c.nreg kqN ≤ 4)
    (hW : c.nreg aB + 5 * c.nreg sP + 3 ≤ W) (hW4 : 4 ≤ W) :
    IRS P W c₀ stopLab c 84 (fun c' =>
      (agreesOn q c' c, ¬ KStR q) ∧ c'.nmem = c.nmem ∧ c'.nreg kqN ≤ 4 ∧
      c'.lblOf kqN kqL = addLs (c.lblOf kqN kqL) (stopLabs c.nmem (c.nreg aB) (c.nreg sP)) ∧
      (c.nmem (c.nreg aB + 5 * c.nreg sP) = 1 → c'.nreg kqA = 1) ∧
      (c.nmem (c.nreg aB + 5 * c.nreg sP) ≠ 1 → c'.nreg kqA = c.nreg kqA)) := by
  refine IRS.seq (K₂ := 79) (auto ldAux_irs) ?_
  rintro c₁ hI₁ - - ⟨a1, a2, a3⟩
  have nL : ∀ q, LblR kqN kqL q → q ≠ kqX ∧ q ≠ kqV := by grind
  have lb1 : c₁.lblOf kqN kqL = c.lblOf kqN kqL := auto kqLblOf_eq
  have fr1 : agreesOn q c₁ c, ¬ KStR q := by grind
  have eN1 : c₁.nreg kqN = c.nreg kqN := by grind
  refine kqIsOne_irs hI₁ (hK₀.fix hI₁) (fun h1 => ?_) fun h1 => ?_
  · rw [a2] at h1
    refine (anchL_irs hI₁ hK₀ (by omega) (by omega) hW4).mono le_rfl ?_
    rintro c' ⟨b1, b2, b3⟩
    refine ⟨by grind, by grind, b2, ?_, fun _ => b1,
      by omega⟩
    grind [stopLabs]
  grind [addLs, stopLabs]
