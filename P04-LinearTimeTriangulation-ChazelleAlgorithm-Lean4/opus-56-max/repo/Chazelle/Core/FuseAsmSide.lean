module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmCtx

/-!
# WP-F fusion assembly, part 21: the query lists of the two sides

* `endPart S G`: the chord-end queries of the normal form whose handle is in register `G`,
  written at the allocator (base saved in `S`, count in `70128`) (`endPart_exec`).
* `sideQ₀`: the query list of side `0`: `endQL N₁.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀)`;
  `sideQ₁`: the query list of side `1`: `endQL N₂.chords ++ (t'₁ ++ t'₀ ++ k₁)`.
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs

@[expose] public section

variable {W S G A : ℕ}

/-- Initialisation of the chord-end queries. -/
def sqInit (S G : ℕ) : Stmt := block [.constN 70105 1, .constN 70106 5, .constN 70108 0,
  .copyN S ALLOC, .loadN 70100 G, .constN 70131 3, .addN 70132 G 70131, .loadN 70101 70132,
  .constN 70102 0]

/-- The query count after the chord-end queries. -/
def sqMid : Stmt := block [.addN 70128 70100 70100]

/-- The chord-end queries. -/
def endPart (S G : ℕ) : Stmt := sqInit S G ;; qlLoop ;; sqMid

/-- The registers written by `endPart S G`. -/
def Bend (S r : ℕ) : Bool := decide (70100 ≤ r ∧ r ≤ 70108) || r == 70128 || r == 70131 ||
  r == 70132 || r == S || r == ALLOC

attribute [grind =] Bend

set_option maxHeartbeats 16000000 in
theorem endPart_exec {P : Polygon} (c : Config) (hw : WordsBounded W c)
    (hS : S = 70150 ∨ S = 70151) (hGr : G = 70003 ∨ G = 70004) {N : NF}
    {M : Model} (hN : NFWithin c.nmem (c.nreg G) A N) (hA : A ≤ c.nreg ALLOC)
    (hIs : M.IsNF P.sheared N) (hnW : P.n ≤ W)
    (hroom : c.nreg ALLOC + 22 * N.nChords + 20 ≤ W) :
    ∃ c' k, Exec P W (endPart S G) c c' k ∧ k ≤ 22 * N.nChords + 13 ∧
      6 * N.nChords ≤ k ∧
      c'.nreg S = c.nreg ALLOC ∧
      c'.nreg ALLOC = c.nreg ALLOC + 3 * (endQL N.chords).length ∧
      c'.nreg 70128 = (endQL N.chords).length ∧
      c'.nreg 70105 = 1 ∧ c'.nreg 70108 = 0 ∧
      ChordListAt c'.nmem (c.nreg ALLOC) (endQL N.chords) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, Bend S r = false) ∧ sameRest c' c := by
  obtain_A₀
  have hA' : c.nreg 9999 = A₀ := hA₀
  obtain ⟨Hd, hHd⟩ : ∃ x, c.nreg G = x := by grind
  rw [hHd] at hN
  have hat := hN.nfAt
  obtain ⟨hK, -, -, -, -, hch, -⟩ := hat
  obtain ⟨hB7, hch', -⟩ := Gran.nf_areas hN
  set K := N.nChords with hKdef
  have hKc : c.nmem Hd = K := hK
  obtain ⟨CB, hCB⟩ : ∃ x, c.nmem (Hd + 3) = x := by grind
  rw [hCB] at hch hch'
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (sqInit S G) c 9 c₁,
    (c₁.nreg 70105 = 1 ∧ c₁.nreg 70106 = 5 ∧ c₁.nreg 70108 = 0 ∧ c₁.nreg S = A₀ ∧
        c₁.nreg 70100 = K ∧ c₁.nreg 70101 = CB ∧ c₁.nreg 70102 = 0 ∧ c₁.nreg ALLOC = A₀ ∧
        (agreesOn r c₁ c, (r < 70100 ∨ 70108 < r) → r ≠ S → r ≠ 70131 → r ≠ 70132) ∧
        c₁.nmem = c.nmem ∧ sameRest c₁ c) := by
    unfold sqInit
    rcases hS with rfl | rfl <;> rcases hGr with rfl | rfl <;>
    · exec_block
      all_goals try omega
      all_goals try (simp (disch := omega) only [Machine.upd_same,
        Machine.upd_other, hHd]; omega)
      refine ⟨rfl, ?_⟩
      simp (disch := omega) only [Machine.upd_same, Machine.upd_other, hHd, hA', ALLOC]
      and_intros
      all_goals first | trivial | exact hKc | exact hCB |
        (intro r h1 h2 h3 h4; simp (disch := omega) only [Machine.upd_other])
  obtain ⟨q05, q06, q08, qS, q00, q01, q02, qA, qr, qm, qrr, qrm, qo⟩ := q
  obtain ⟨-, -, -, -, -, -, -, -, -, hhQ, -⟩ := hIs
  have_hn
  have I0 : QLI W K CB A₀ c₁ c₁ := ⟨e₁.wb_right, by omega, by omega, by omega,
    by omega, by omega, by omega, rfl, rfl, rfl⟩
  obtain ⟨c₂, k₂, e₂, hk₂, hk₂', I₂, h₂⟩ := auto qlLoop_exec (P := P) q05 q06 q08 q00
    _
    _
    _ _ K c₁ I0
  have w₂ := I₂.wb
  have g₂ := I₂.regs
  have r00 : c₂.nreg 70100 = K := by
    grind
  obtain ⟨c₃, k₃, e₃, hk₃, t28, tr, tm, trr, trm, tou⟩ : runsEq P W sqMid c₂ 1 c₃,
    c₃.nreg 70128 = 2 * K ∧ keeps c₃ c₂ [70128] ∧
      c₃.nmem = c₂.nmem ∧ sameRest c₃ c₂ := by
    exec_block
    all_goals grind
  have hlen : (endQL N.chords).length = 2 * K := endQL_length _
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, by omega, ?_, ?_, by omega, ?_, ?_, ?_, fun a ha => ?_,
    fun r hr => ?_, by rw [trr, I₂.rr, qrr], by rw [trm, I₂.rm, qrm], by rw [tou, I₂.out, qo]⟩
  · grind
  · rw [auto tr, I₂.alloc, h₂, hlen, hA₀]; ring
  · grind
  · grind
  · rw [tm, hA₀]
    have hdone := I₂.done
    rw [h₂] at hdone
    refine chordList_endQL (m₀ := c₁.nmem) (CB := CB) (fun i hi => ?_) (by grind)
    grind [NF.chord]
  · rwd [tm, I₂.low, qm]
  grind
