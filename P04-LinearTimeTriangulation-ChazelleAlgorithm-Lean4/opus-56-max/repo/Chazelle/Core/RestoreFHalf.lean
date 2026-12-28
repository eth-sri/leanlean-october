module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFTest

/-!
# WP-E, the search on the RAM (`FindOK`), part 3: halving a code (finding R-D3)

`halfS`: `81121 := ⌊x / 2⌋` and `81122 := x mod 2` for `x` in `81120`.  The RAM has no division;
the context of the search stores `⌊y / 2⌋` for `y ≤ n` at the address read at `g + 3`
(`MemCtx.Halves`).  Subtract `2 ⌊n/2⌋` (adding `⌊n/2⌋`) until `x ≤ n`, then read the table:
`O(x / n)` steps.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs

/-- The loop body of the halving. -/
def halfBodyL : List Instr := [.subN 81120 81120 81022, .addN 81121 81121 81023]

/-- The end of the halving: read the table, then the parity. -/
def halfEndL : List Instr := [.addN 81124 81004 81014, .loadN 81124 81124,
  .addN 81124 81124 81120, .loadN 81124 81124, .addN 81121 81121 81124,
  .addN 81124 81121 81121, .subN 81122 81123 81124]

/-- **Halving**: `81121 := 81120 / 2`, `81122 := 81120 % 2` (`81120`, `81123`, `81124` are
scratch). -/
def halfS : Stmt :=
  Stmt.block [.copyN 81123 81120, .constN 81121 0] ;;
    .whileLtN 81020 81120 (Stmt.block halfBodyL) ;; Stmt.block halfEndL

/-! ## Register effects -/

section
variable (m f : ℕ → ℕ)

theorem halfBody_eff :
    regB m halfBodyL f 81120 = f 81120 - f 81022 ∧
      regB m halfBodyL f 81121 = f 81121 + f 81023 ∧
      ∀ q, q ≠ 81120 → q ≠ 81121 → regB m halfBodyL f q = f q := by
  refine ⟨by simp [halfBodyL, regB, regI, upd], by simp [halfBodyL, regB, regI, upd],
    fun q h1 h2 => regB_other m _ f fun i hi => ?_⟩
  grind [dstI, halfBodyL]

theorem halfEnd_eff :
    regB m halfEndL f 81121 = f 81121 + m (m (f 81004 + f 81014) + f 81120) ∧
      regB m halfEndL f 81122 =
        f 81123 - (f 81121 + m (m (f 81004 + f 81014) + f 81120) +
          (f 81121 + m (m (f 81004 + f 81014) + f 81120))) ∧
      ∀ q, q ≠ 81121 → q ≠ 81122 → q ≠ 81124 → regB m halfEndL f q = f q := by
  refine ⟨by simp [halfEndL, regB, regI, upd], by simp [halfEndL, regB, regI, upd],
    fun q h1 h2 h3 => regB_other m _ f fun i hi => ?_⟩
  simp only [halfEndL, List.mem_cons, List.not_mem_nil, or_false] at hi
  grind [dstI]

end

/-- The cost bound of a halving of `x`. -/
def halfK (n x : ℕ) : ℕ := 4 * (x / (2 * (n / 2))) + 11

attribute [grind =] halfK

variable {E : FEnv} {c₀ c : Config}

section
variable (hE : FGood E c₀)
include hE

/-- The halving table in a configuration of the search. -/
theorem halves_at (hI : FInv E.W c₀ c) :
    c.nreg 81004 + 3 < c.nreg ALLOC ∧ ∀ x, x ≤ E.P.n →
      c.nmem (c.nreg 81004 + 3) + x < c.nreg ALLOC ∧
      c.nmem (c.nmem (c.nreg 81004 + 3) + x) = x / 2 := by
  have hag := hI.agree hE
  rw [show c.nreg 81004 = E.g by rw [auto hI.hin, hE.i4]]
  exact hE.hhalf _ _ _ _ (E.X.mono _ _ _ _ _ (hI.allocA hE) (auto E.X.local_ _ _ _ _ _ _ hE.hX))

/-- **Halving** as a run step of the search. -/
theorem halfS_fs {B : Finset ℕ} (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
    {x : ℕ} (hx : c.nreg 81120 = x) (hroom : c.nreg ALLOC + halfK E.P.n x ≤ E.W) :
    FRS B E.P E.W c₀ halfS c (halfK E.P.n x) (fun c' => c'.nreg 81121 = x / 2 ∧
      c'.nreg 81122 = x % 2 ∧ keeps c' c [81120, 81121, 81122, 81123, 81124]) := by
  have hn3 := hE.hG.1.1
  have fx : ∀ c', FInv E.W c₀ c' → c'.nreg 81020 = E.P.n ∧ c'.nreg 81022 = 2 * (E.P.n / 2) ∧
      c'.nreg 81023 = E.P.n / 2 ∧ c'.nreg 81014 = 3 := fun c' hI' =>
    ⟨by rw [auto hI'.hin, hE.pn],
      by rw [auto hI'.hin, hE.nE],
      by rw [auto hI'.hin, hE.hE2],
      by rw [auto hI'.hin, hE.k3]⟩
  have hxW : x ≤ E.W := by rw [← hx]; exact hI.hw.1 81120
  set nE := 2 * (E.P.n / 2) with hnE
  have hnE2 : 2 ≤ nE := by omega
  refine (FRS.seq (K₂ := 4 * (x / nE) + 9) (FRS.block hB _ hI (by
      grind [okI, okB]))
    fun c₁ hI₁ _ h₁ => ?_).mono (by grind) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.copyN 81123 81120, .constN 81121 0] c.nreg q :=
    fun q => by rw [h₁]
  have c1a : c₁.nreg 81123 = x := by rw [e₁]; simp [regB, regI, upd, hx]
  have c1b : c₁.nreg 81121 = 0 := by rw [e₁]; simp [regB, regI, upd]
  have c1c : c₁.nreg 81120 = x := by rw [e₁]; simp [regB, regI, upd, hx]
  have c1fr : keeps c₁ c [81121, 81123] := fun q h1 h2 => by
    rw_e₁
  have_hA₁
  -- the loop
  let I : Config → Prop := fun c' => c'.nreg 81123 = x ∧ c'.nreg 81120 + 2 * c'.nreg 81121 = x ∧
    ∀ q, q ≠ 81120 → q ≠ 81121 → q ≠ 81122 → q ≠ 81123 → q ≠ 81124 → c'.nreg q = c.nreg q
  obtain ⟨f20, f22⟩ := fx c hI
  have hpos : ∀ c', I c' → c'.nreg 81020 < c'.nreg 81120 → 0 < c'.nreg 81120 / nE := by
    intro c' hc' ht
    rwd [hc'.2.2, f20] at ht
    exact auto Nat.div_pos
  refine FRS.seq (K₂ := 7) ((FRS.while I (fun c' => c'.nreg 81120 / nE) 2 hpos (by
      intro c' hI' hc' ht _
      obtain ⟨g20, g22, g23, -⟩ := fx c' hI'
      obtain ⟨i1, i2, i3⟩ := hc'
      rw [g20] at ht
      refine (FRS.block hB halfBodyL hI' (by
          simp only [halfBodyL, okB, okI, regI, FScr, FOut]
          grind)).mono (by simp [halfBodyL]) fun c'' h'' => ?_
      obtain ⟨b0, b1, bfr⟩ := halfBody_eff c'.nmem c'.nreg
      have e'' : ∀ q, c''.nreg q = regB c'.nmem halfBodyL c'.nreg q := fun q => by rw [h'']
      rw [g22] at b0
      rw [g23] at b1
      refine ⟨⟨by grind, ?_, fun q h1 h2 h3 h4 h5 => ?_⟩,
        ?_⟩
      · grind
      · rw [e'', bfr q h1 h2]; exact auto i3 q
      · have hsd := Nat.sub_mul_div (c'.nreg 81120) nE 1
        grind) hI₁ (by grind)
    (by
      grind)).mono (by grind) fun _ h => h)
    fun c₂ hI₂ _ ⟨⟨j1, j2, j3⟩, jt⟩ => ?_
  -- the end: the table
  obtain ⟨g20, -, -, g14⟩ := fx c₂ hI₂
  rw [g20, not_lt] at jt
  obtain ⟨hg3, htab⟩ := halves_at hE hI₂
  obtain ⟨ht1, ht2⟩ := htab _ jt
  have hAW := hI₂.hw.1 ALLOC
  refine (FRS.block hB halfEndL hI₂ (by
      simp only [halfEndL, okB, okI, regI, FScr, FOut]
      refine ⟨by omega,
        by omega, by grind,
        by omega, ⟨by omega, ?_⟩,
        ⟨by omega, ?_⟩, by omega,
        trivial⟩ <;> simp [upd, g14] <;> omega)).mono (by simp [halfEndL]) fun c₃ h₃ => ?_
  obtain ⟨e1, e2, efr⟩ := halfEnd_eff c₂.nmem c₂.nreg
  have e₃ : ∀ q, c₃.nreg q = regB c₂.nmem halfEndL c₂.nreg q := fun q => by rw [h₃]
  rw [g14, ht2] at e1 e2
  refine ⟨by grind, by rw [e₃, e2, j1]; omega, fun q h1 h2 h3 h4 h5 => ?_⟩
  rw [e₃, auto efr q]; exact auto j3 q
