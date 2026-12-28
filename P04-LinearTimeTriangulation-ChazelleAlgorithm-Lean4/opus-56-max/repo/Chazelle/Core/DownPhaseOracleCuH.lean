module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleCuR7

/-!
# WP-M (E7-B): the interior cutter

`cuI cu`: on a chain descriptor (kind `0`) the chain cutter `cu` itself; on the descriptor of the
interior model (kind `1`) the set-up `frontC` and the query `queryC cu` (one or two sub-queries
through chains of `Q`, each one or two calls of `cu`, recorded as slots, and the assembly of the
translated pieces).

**`interiorCutter_of`**: from a cutter for the chain models (`OkModel`, bands `oracleBands`, piece
bound and cost `G`, granularity bound `H`), `cuI cu` is a cutter for `OkI` (chain models and the
interior model of `Qof P`), with bands `ioBands = insert bUp oracleBands`, piece bound and cost
`GI G γ = 172 G γ + 2408 (⌈log₂ γ⌉ + 1) + 6400`, and the same `H`.
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK
open Chazelle.Chain (sideInArc)
open ShootCut (Pc KPath)

@[expose] public section

/-- **The interior cutter.** -/
def cuI (cu : Stmt) : Stmt :=
  block [.loadN 170099 150000, .constN 170098 1] ;;
    .ifLtN 170099 170098 cu (frontC ;; queryC cu)

/-- The piece bound and cost of the interior cutter. -/
def GI (G : ℕ → ℕ) (γ : ℕ) : ℕ := 172 * G γ + 2408 * (Nat.clog 2 γ + 1) + 6400

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface}

theorem loadC_exec (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W) :
    runsEq P W (block [.loadN 170099 150000, .constN 170098 1]) c 2 c',
      c'.nreg 170099 = c.nmem (c.nreg 150000) ∧ c'.nreg 170098 = 1 ∧
      FrameB (fun r => decide (r = 170098 ∨ r = 170099)) c c' := by
  suffices h : ∃ c' k, Exec P W (block [.loadN 170099 150000, .constN 170098 1]) c c' k ∧ k = 2 ∧
      c'.nreg 170099 = c.nmem (c.nreg 150000) ∧ c'.nreg 170098 = 1 by
    obtain ⟨c', k, e, h1, h2, h3⟩ := h
    exact ⟨c', k, e, h1, h2, h3, auto exec_frameB⟩
  exec_block
  all_goals grind

set_option hygiene false

local macro "intro_i_2" : tactic => `(tactic| (
    intro i hi
    rw [show c₃.nmem (rd c₃ bCut 10) = ps.length from hq] at hi))

/-- **The interior cutter.** -/
theorem interiorCutter_of {cu : Stmt} {G H : ℕ → ℕ}
    (hcu : CutterOK cu oracleBands G H O.gradeCtx OkModel) :
    CutterOK (cuI cu) ioBands (GI G) H O.gradeCtx OkI := by
  intro P W c hw hpre hcost
  obtain ⟨hG, hHW, hX, hcap, hMDWF, M, hMD, hOk, hsP, heP, hs1, he1, hin1⟩ := hpre
  unfold hostWords at hHW
  beta_reduce at hcost
  have_hQ_2
  obtain ⟨c₁, k₁, e₁, hk₁, a99, a98, F₁⟩ := auto loadC_exec (P := P) c
  have f₁ : keeps c₁ c [170098, 170099] := by grind
  have Fr₁ := frameIO_of_frameB (fun r h => load_io h) F₁ k₁
  have rk : ∀ i, i < 20 → rd c₁ bCut i = rd c bCut i := fun i hi =>
    auto f₁
  have hm₁ := F₁.2.2.1
  have hA₁ : c₁.nreg ALLOC = c.nreg ALLOC := auto f₁
  have r0 := auto rk 0
  have r1 := auto rk 1
  have r2 := auto rk 2
  have r3 := auto rk 3
  have r4 := auto rk 4
  have r9 := auto rk 9
  have r13 := auto rk 13
  by_cases hk : c.nmem (c.nreg 150000) = 0
  · -- a chain descriptor: the chain cutter itself
    have hOk' := auto okModel_of_okI
    obtain ⟨c₂, k₂, e₂, hk₂, hpost, F₂⟩ := auto hcu P W c₁ e₁.wb_right _ (by grind [GI])
    refine ⟨c₂, _, e₁ ;; auto .ifLtN_true, ?_, fun M' hM' => ?_,
      auto (Fr₁.trans (F₂.mono oracleBands_sub_io le_rfl)).mono (by simp)⟩
    · beta_reduce at hk₂ ⊢
      rw [r9] at hk₂
      have : G (rd c bCut 9) + 3 ≤ GI G (rd c bCut 9) := by unfold GI; omega
      omega
    · have hp := hpost M' (by rw [r0, hm₁]; omega)
      simp only [r1, r2, r3, r4, r9, hA₁] at hp
      obtain ⟨p1, p2, p3, prest⟩ := hp
      exact ⟨p1, p2, p3.trans (by unfold GI; omega), prest⟩
  · -- the interior model
    obtain ⟨hk1, hbit, hMI⟩ : c.nmem (rd c bCut 0) = 1 ∧
        (c.nmem (rd c bCut 0 + 1) = 1 ↔ P.sheared.LeftInside) ∧
        M = P.sheared.interiorModel := by
      rcases hMD with ⟨h0, -⟩ | h
      · exact absurd h0 hk
      omega
    subst hMI
    have hmn : P.sheared.interiorModel.W.n = P.sheared.n := mi_n
    -- the set-up
    obtain ⟨c₂, k₂, e₂, hk₂, S₂, hfree, hA₂, F₂⟩ := frontC_exec c₁ e₁.wb_right hG hHW
      (by show O.gradeCtx.holds P c₁.nmem (rd c₁ bCut 13) (c₁.nreg ALLOC)
          grind)
      (by show rd c₁ bCut 9 ≤ O.gradeCtx.cap P c₁.nmem (rd c₁ bCut 13)
          grind)
      (by show rd c₁ bCut 0 + 6 ≤ c₁.nreg ALLOC
          rw [hA₁, r0]; exact hMDWF.1)
      (by show c₁.nmem (rd c₁ bCut 0 + 1) = 1 ↔ _
          grind) (by grind [GI])
    have se1 : (statC c₁).e₁ = rd c bCut 1 := r1
    have sh1 : (statC c₁).h₁ = rd c bCut 2 := r2
    have se2 : (statC c₁).e₂ = rd c bCut 3 := r3
    have sh2 : (statC c₁).h₂ = rd c bCut 4 := r4
    have sγ : (statC c₁).γ = rd c bCut 9 := r9
    have q : QFacts P.sheared (statC c₁).e₁ (statC c₁).h₁ (statC c₁).e₂ (statC c₁).h₂ := by
      exact ⟨by rw [hQ]; exact Chazelle.Jordan.simple_three_le hG.1, (goodShear_epsOf hG.2).2.1, by omega, by omega,
        by grind, by grind⟩
    obtain ⟨c₃, k₃, ps, e₃, hk₃, hne, hlen, hAL, hq, hLE, hr, hkp, hv, F₃⟩ :=
      auto queryC_exec hcu c₂ e₂.wb_right S₂ hfree q _ (by
        rw [hA₂, hA₁, sγ]
        unfold GI at hcost
        grind)
    rw [se1, sh1, se2, sh2] at hkp
    rw [sγ] at hlen hv
    refine ⟨c₃, _, e₁ ;; auto .ifLtN_false _ (e₂ ;; e₃), ?_, fun M' hM' => ?_,
      auto ((Fr₁.trans F₂).trans F₃).mono (by simp)⟩
    · beta_reduce
      grind [GI]
    · have hM'I : M' = P.sheared.interiorModel := by
        grind [ModelDescAt]
      subst hM'I
      set K := P.sheared.interiorModel.key P.sheared with hK
      set A := c₃.nreg 150010 with hAd
      have hsb := pkey_bd hsP hs1
      have heb := pkey_bd heP he1
      rw [hmn] at hsb heb
      obtain ⟨-, -, hmod, -⟩ := qplan q
      rw [se1, sh1, se2, sh2] at hmod
      have hy1 := heP.2.1
      have hle := auto ee_bound
        (h₂ := nh P.sheared (rd c bCut 3) (rd c bCut 4)) _ hsP.1
        (by rw [auto param_nh]; omega)
      rwd [param_nh] at hle
      obtain ⟨o1⟩ := cut_out hkp hv hne (by rw [key_eq]) (by
          refine ⟨(((rd c bCut 1 + eeOf P.sheared (rd c bCut 1) (rd c bCut 2) (rd c bCut 3)
            (nh P.sheared (rd c bCut 3) (rd c bCut 4))) / P.sheared.n : ℕ)), ?_⟩
          rw [key_eq]
          set a := rd c bCut 1 + eeOf P.sheared (rd c bCut 1) (rd c bCut 2) (rd c bCut 3)
            (nh P.sheared (rd c bCut 3) (rd c bCut 4)) with ha
          have e1 := Nat.mod_add_div a P.sheared.n
          rw [hmod] at e1
          have e2 : ((rd c bCut 3 : ℕ)) + P.sheared.n * ((a / P.sheared.n : ℕ) : ℝ) = a := by
            exact_mod_cast e1
          have e3 : (a : ℝ) = rd c bCut 1 + eeOf P.sheared (rd c bCut 1) (rd c bCut 2) (rd c bCut 3)
              (nh P.sheared (rd c bCut 3) (rd c bCut 4)) := by grind
          simp only [Int.cast_natCast]
          linarith) hsb heb (by linarith)
      -- the list in memory
      have hlenq : c₃.nmem (rd c₃ bCut 10) = ps.length := hq
      have hpne := List.length_pos_iff.2 hne
      have hvi : ∀ i hi, PcV P P.sheared.interiorModel c₃.nmem (c₃.nreg ALLOC)
          (H (rd c bCut 9)) (rdPc c₃.nmem A i) := fun i hi => by
        rw [hr i hi]; exact hv _ (List.getElem_mem hi)
      dsimp only
      refine ⟨by rw [hA₁] at hA₂; show c.nreg ALLOC ≤ A; omega,
        by show A + 1 + 7 * c₃.nmem A ≤ c₃.nreg ALLOC; omega,
        by show c₃.nmem A ≤ GI G (rd c bCut 9); rw [hq]; unfold GI; omega,
        by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show K (rdPc c₃.nmem A 0).s = K ⟨rd c bCut 1, rd c bCut 2⟩
        grind
      · show K (rdPc c₃.nmem A (c₃.nmem A - 1)).e = K ⟨rd c bCut 3, rd c bCut 4⟩
        grind
      · intro_i_2
        show K (rdPc c₃.nmem A i).e = K (rdPc c₃.nmem A (i + 1)).s
        grind
      · intro i hi
        show sideInArc (K (rdPc c₃.nmem A i).s) (K ⟨rd c bCut 3, rd c bCut 4⟩)
          (K (rdPc c₃.nmem A i).e)
        grind
      · intro_i_2
        exact (hvi i hi).2.2.2.2.2.1
      · intro_i_2
        exact (hvi i hi).2.2.2.2.2.2
      · intro_i_2
        have h := hvi i hi
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      · intro_i_2
        exact (hvi i hi).2.2.2.2.1
