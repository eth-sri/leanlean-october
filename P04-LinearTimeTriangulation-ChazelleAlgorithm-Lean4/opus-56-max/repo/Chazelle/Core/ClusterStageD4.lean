module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterStageD3

/-!
# WP-I, part 56: stage D3 — the initial work stack

`stkS` scans the blocks `b < μ`; the block `b` occupies the positions
`[cntLt b, cntLt (b + 1))` (its end is `CNT[b]` after the placement), and is pushed on the stored
stack (with `pushOne 0`) when it has more than `s` items. The stack after the scan is `segL`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

/-- The pushed blocks among the first `j`, the last one first. -/
noncomputable def segL (s μ : ℕ) (bo : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 => optSeg s (cntLt bo μ j) (cntLt bo μ (j + 1)) ++ segL s μ bo j

theorem segL_length_le (s μ : ℕ) (bo : ℕ → ℕ) (j : ℕ) : (segL s μ bo j).length ≤ j := by
  induction j with
  | zero => simp [segL]
  | succ j ih =>
    simp only [segL, List.length_append, optSeg]
    grind

/-- One block of the stack scan. -/
def stkBody : Stmt := block [.addN 130872 130072 130870, .loadN 130671 130872,
  .copyN 130670 130871] ;; pushOne 0 ;; block [.copyN 130871 130671,
  .addN 130870 130870 130001]

/-- **The initial work stack.** -/
def stkS : Stmt := block [.constN 130870 0, .constN 130871 0, .constN 130701 0] ;;
  .whileLtN 130870 130011 stkBody

/-- The registers of the stack scan. -/
def StkRG (r : ℕ) : Prop :=
  (130870 ≤ r ∧ r ≤ 130872) ∨ (130670 ≤ r ∧ r ≤ 130671) ∨ (130701 ≤ r ∧ r ≤ 130703)

attribute [grind =] StkRG

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
theorem stkS_exec {g : GV} {c : Config} (hw : WordsBounded W c) (hG : GR g c) {s : ℕ}
    {bo : ℕ → ℕ} (hs : c.nreg 130674 = s) (hS : c.nreg 130700 = g.base 46)
    (hcnt : ∀ b, b < g.μ → c.nmem (g.base 42 + b) = cntLt bo g.μ (b + 1)) (hW : g.END ≤ W) :
    runs P W stkS c (20 * g.μ + 5) c', WordsBounded W c' ∧
      PFr StkRG (fun a => g.base 46 ≤ a ∧ a < g.base 46 + 2 * g.μ) c c' ∧
      c'.nreg 130701 = 2 * (segL s g.μ bo g.μ).length ∧
      segL s g.μ bo g.μ = stkList c'.nmem (g.base 46) (segL s g.μ bo g.μ).length := by
  have hU := g.U_ge; have hE := g.END_eq; have b42 := g.base_eq 42; have b46 := g.base_eq 46
  set Am : ℕ → Prop := fun a => g.base 46 ≤ a ∧ a < g.base 46 + 2 * g.μ with hAm
  unfold stkS
  obtain ⟨c1, k1, e1, hk1, hw1, h70, h71, htp1, hf1⟩ : runsEq P W (block [.constN 130870 0, .constN 130871 0, .constN 130701 0]) c 3 c1,
    WordsBounded W c1 ∧ c1.nreg 130870 = 0 ∧ c1.nreg 130871 = 0 ∧ c1.nreg 130701 = 0 ∧
      PFr StkRG Am c c1 := by
    exec_block
    all_goals grind [PFr]
  have hG1 := hG.frame fun r hr => auto hf1.1 r
  obtain ⟨c', k, e, hk', hw', hi', hn', h71', htp', hL', hf'⟩ := forN (P := P) (W := W)
    (ri := 130870) (rn := 130011) (body := stkBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130870 = j ∧ c'.nreg 130011 = g.μ ∧
      c'.nreg 130871 = cntLt bo g.μ j ∧ c'.nreg 130701 = 2 * (segL s g.μ bo j).length ∧
      segL s g.μ bo j = stkList c'.nmem (g.base 46) (segL s g.μ bo j).length ∧
      PFr StkRG Am c c')
    g.μ 18 (by grind)
    (fun j c2 hj ⟨hw2, hi2, hn2, h712, htp2, hL2, hf2⟩ => by
      have_hG2
      have r72 := auto hG2.rbase 42
      have r1 := hG2.one
      have hlen := segL_length_le s g.μ bo j
      have mj : c2.nmem (g.base 42 + j) = cntLt bo g.μ (j + 1) := by
        grind [PFr]
      obtain ⟨c3, k3, e3, hk3, hw3, h670, h671, htp3, h703, hf3, hm3⟩ : runsEq P W (block [.addN 130872 130072 130870, .loadN 130671 130872, .copyN 130670 130871]) c2 3 c3,
        WordsBounded W c3 ∧ c3.nreg 130670 = cntLt bo g.μ j ∧
          c3.nreg 130671 = cntLt bo g.μ (j + 1) ∧ c3.nreg 130701 = c2.nreg 130701 ∧
          c3.nreg 130870 = j ∧
          (agreesOn r c3 c2, ¬ StkRG r) ∧ c3.nmem = c2.nmem ∧
          sameRest c3 c2 := by
        exec_block
        all_goals grind
      obtain ⟨c4, k4, e4, hk4, hw4, hm4, htp4, hr4, hrr4⟩ := auto pushOne_exec (P := P) hw3 0 (s := s) (bS := g.base 46)
        (tp := 2 * (segL s g.μ bo j).length)
        _ _ h670 h671
        (by rw [auto hf3, auto hf2.1]; omega)
        (by rw [auto hf3, auto hf2.1]; omega)
      obtain ⟨hL5, htp5, hout5⟩ := auto pushF_stk (bS := g.base 46) (s := s) (a := cntLt bo g.μ j)
        (b := cntLt bo g.μ (j + 1)) (q := (c3.nmem, 2 * (segL s g.μ bo j).length)) _ rfl
      rw [← show (c4.nmem, c4.nreg 130701) = pushF (g.base 46) s (cntLt bo g.μ j)
          (cntLt bo g.μ (j + 1)) (c3.nmem, 2 * (segL s g.μ bo j).length) by
          grind [pushF]] at hL5 htp5 hout5
      have hlen' := segL_length_le s g.μ bo (j + 1)
      have r1' : c4.nreg 130001 = 1 := by
        grind
      have h70' : c4.nreg 130870 = j := by
        grind
      have h671' : c4.nreg 130671 = cntLt bo g.μ (j + 1) := by
        grind
      obtain ⟨c6, k6, e6, hk6, hw6, h70'', h71'', hr6, hm6, hrr6⟩ : runsEq P W (block [.copyN 130871 130671, .addN 130870 130870 130001]) c4 2 c6,
        WordsBounded W c6 ∧ c6.nreg 130870 = j + 1 ∧ c6.nreg 130871 = cntLt bo g.μ (j + 1) ∧
          keeps c6 c4 [130870, 130871] ∧ c6.nmem = c4.nmem ∧
          sameRest c6 c4 := by
        exec_block
        all_goals grind
      have hseg : segL s g.μ bo (j + 1) = optSeg s (cntLt bo g.μ j) (cntLt bo g.μ (j + 1)) ++
          segL s g.μ bo j := rfl
      refine ⟨c6, k3 + (k4 + k6), e3 ;; e4 ;; e6, by omega, hw6, h70'', ?_, h71'', ?_,
        ?_, ?_⟩
      · grind
      · grind
      · grind
      · refine hf2.trans ⟨fun r hr => ?_, ?_, ?_, ?_, fun a ha => ?_⟩
        · rw [auto hr6, auto hr4,
            auto hf3]
        · grind
        · grind
        · grind
        · rw [hm6]
          grind)
    (j₀ := 0) ⟨hw1, h70, hG1.rμ, by rw [h71]; simp [cntLt], by grind [segL],
      by simp [segL, stkList], hf1⟩ (Nat.zero_le _)
  exact ⟨c', k1 + k, e1 ;; e, by omega, hw', hf', htp', hL'⟩
