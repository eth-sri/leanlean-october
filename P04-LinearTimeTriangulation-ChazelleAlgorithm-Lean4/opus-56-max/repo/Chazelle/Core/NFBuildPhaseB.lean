module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildPhaseB2

/-!
# WP-C (BuildNF), RAM part 24: phase B writes `buildNF`

`phaseB_exec`: from the state after the sort (`K > 0`), `phaseB = phaseB1; regPhase` writes the
normal form `buildNF M Q L E` at `H = ALLOC` (`NFWithin` below the new allocator
`H + sizeB K`), with the handle in `r40003`.
-/

namespace Chazelle.Core.BuildRam

open Machine Programs
open BuildNF (cf af chordRec arcRec keyA wA upC dnC stk gapsB cw)

@[expose] public section

/-- **Phase B** (`K > 0`). -/
def phaseB : Stmt := .seq phaseB1 regPhase

/-- The registers phase B writes: bands `bSign`, `bBuild` and the allocator. -/
def BphaseB (r : ℕ) : Bool :=
  decide (r = 9999 ∨ (10000 ≤ r ∧ r < 20000) ∨ (40000 ≤ r ∧ r < 50000))

attribute [grind =] BphaseB

theorem wr_phaseB : wrM BphaseB phaseB = true := by
  simp only [phaseB, phaseB1, wrM, show wrM BphaseB setupB = true from wrM_of_wr (wr_mono (fun r hr => by
      simp only [BsetupB, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [BphaseB, decide_eq_true_eq]; omega) wr_setupB), show wrM BphaseB lohiS = true from wrM_of_wr (auto wr_mono _ wr_lohiS), show wrM BphaseB passLoop = true by
      have := wrM_mono (B' := BphaseB) (fun r hr => ?_) wr_passBody
      · grind [wrM, passLoop]
      · cases hb : Bpass r
        · grind
        · by_contra_hc
          grind, show wrM BphaseB regPhase = true from wrM_mono (by grind) wr_regPhase, Bool.and_self]

section exec

variable {P : Polygon} {W : ℕ}

set_option hygiene false

local macro "simp_hAdef" : tactic => `(tactic| (
    simp only [← hAdef, ← hKdef] at ht hr ⊢
    have := offF_succ (cntF (keyA M P.sheared L E) A)
      (cnt2F (upC M P.sheared L E) (dnC M P.sheared L E) K) r
    have := offF_mono (cntF (keyA M P.sheared L E) A)
      (cnt2F (upC M P.sheared L E) (dnC M P.sheared L E) K) (show r + 1 ≤ K + 1 by omega)))

/-- **Phase B writes the normal form.** -/
theorem phaseB_exec (hG : P.GoodEnv) (hWn : hostWords P.n ≤ W) (c : Config)
    (hw : WordsBounded W c) {M : Model} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {D T SE B H : ℕ}
    (hI : BuildNF.Input M P.sheared L E) (hK : 0 < L.length)
    (hD : c.nreg 40000 = D) (hT : c.nreg 42000 = T) (hN : c.nreg 42001 = 2 * L.length)
    (hB : c.nreg 43001 = B) (hKr : c.nreg 43002 = L.length) (h0 : c.nreg 43010 = 0)
    (h1 : c.nreg 43011 = 1) (hSEr : c.nreg 30005 = SE) (hH : c.nreg 9999 = H)
    (hwf : ModelDescWF P H c.nmem D) (hM : ModelDescAt c.nmem D P.sheared M)
    (hR : RecsAt c.nmem T L) (hTH : T + 8 * L.length ≤ H) (hCL : ChordListAt c.nmem B L)
    (hBH : B + 3 * L.length ≤ H) (hSE : ∀ j, j < E.length → c.nmem (SE + j) = E.getD j 0)
    (hSEH : SE + E.length ≤ H) (hroom : H + sizeB L.length ≤ W) :
    ∃ c' k, Exec P W phaseB c c' k ∧ k ≤ 23604 * L.length + 200 ∧
      sizeB L.length ≤ k ∧ WordsBounded W c' ∧ FrameM BphaseB c c' ∧
      c'.nreg 40003 = H ∧ c'.nreg 9999 = H + sizeB L.length ∧
      sameBelow H c'.nmem c.nmem ∧
      NFWithin c'.nmem H (c'.nreg 9999) (BuildNF.buildNF M P.sheared L E) := by
  set K := L.length with hKdef
  have hlen : E.length = 2 * K := hI.length_E
  obtain ⟨c₃, k₃, x₃, hk₃, hk₃', w₃, C₃, F, c₂, I⟩ := auto phaseB1_exec hG hWn c
  have hgs : gapsB M P.sheared L E E.length = M.gapStarts P.sheared L E := BuildNF.gapsB_full _ _ _ _
  set A := (M.gapStarts P.sheared L E).length with hAdef
  have hAle : A ≤ 2 * K := by
    grind [Core.Model.gapStarts]
  have hkR : ∀ j, j < A → keyA M P.sheared L E j < K + 1 := fun j _ => by
    unfold keyA; rw [BuildNF.arcRec_eq]; have := BuildNF.topR_le hI ((M.gapStarts P.sheared L E).getD j 0 + 1)
    grind
  have hwt : ∀ j, j < A → c₃.nmem (H + 17 + 28 * K + j) = wA M P.sheared L E j := fun j hj => by
    have := (auto I.arcs j).2
    grind [wA]
  have hch : ∀ i, i < K → ∀ f, f < 5 → c₃.nmem (H + 12 + 5 * i + f) = cf (chordRec M P.sheared L E i) f :=
    fun i hi f hf => I.chords i hi (by rw [show (cw E).take E.length = cw E by
                                           rw [List.take_of_length_le (by simp [cw])]]; exact BuildNF.mem_cw hI hi) f hf
  have hu : ∀ i, i < K → c₃.nmem (H + 12 + 5 * i + 3) = upC M P.sheared L E i := fun i hi => by
    grind [upC, cf]
  have hv : ∀ i, i < K → c₃.nmem (H + 12 + 5 * i + 4) = dnC M P.sheared L E i := fun i hi => by
    grind [cf, dnC]
  obtain ⟨c', k, x, hk, hk', w', f', h40003, T1, T2, T3, T4, T5, T6⟩ := regPhase_exec (P := P) c₃ w₃
    C₃ (by rw [I.r102, hgs]) hAle (fun j hj => by
      have := auto (auto I.arcs j).1 0
      grind [keyA, af]) hkR hwt hu hv (fun i hi => by
      have := (BuildNF.chordRec_up_le hI hi).1; unfold upC; omega) (fun i hi => by
      have := (BuildNF.chordRec_up_le hI hi).2; unfold dnC; omega) hroom
  have C' := auto C₃.frame
  refine ⟨c', _, .seq x₃ x, by omega, by grind, w', exec_frameM (.seq x₃ x) wr_phaseB, h40003, C'.rA,
    fun a ha => by rw [T2 a (Or.inl ha), I.low a ha], ?_⟩
  -- the normal form
  intro m' hm'
  rw [C'.rA] at hm'
  have hoff : offF (cntF (keyA M P.sheared L E) A) (cnt2F (upC M P.sheared L E) (dnC M P.sheared L E) K)
      (K + 1) ≤ A + 2 * K := auto offF_R_le
  have hK0 : K ≠ 0 := by omega
  refine auto BuildNF.nfAt_of_tables hI hK0 (CT := H + 12) (AT := H + 12 + 5 * K)
    (RT := H + 12 + 15 * K) (QT := H + 17 + 20 * K) (LT := H + 17 + 22 * K)
    _
    (fun i hi f hf => by
      rw [auto hm', auto T2, hch i hi f hf])
    (fun j hj f hf => by
      rw [auto hm', auto T2]
      have := (auto I.arcs j).1 f hf
      grind)
    _
    (fun r hr t ht => by
      simp_hAdef
      rw [hm' _ (by unfold sizeB; omega), T4 r hr t ht])
    fun r hr t ht => by
      simp_hAdef
      rw [hm' _ (by unfold sizeB; omega), T5 r hr t ht]
