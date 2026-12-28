module

public import Chazelle.Auto
public import Chazelle.Core.ClusterDInit

/-!
# WP-I, part 63: flagging the light levels

`flagS`: for every vertex `v < μ` of a light level (`HL[LEV[v]] = 1`), `DF[v] := 1`; after the
split driver, `DF` then flags `D* = D ∪ H`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

/-- One vertex of the flagging. -/
def flagBody : Stmt := block [.addN 130891 130033 130890, .loadN 130892 130891,
  .addN 130891 130066 130892, .loadN 130893 130891] ;;
  .ifLtN 130893 130001 .skip (block [.addN 130891 130078 130890, .storeN 130891 130001]) ;;
  .instr (.addN 130890 130890 130001)

/-- **Flag the light levels.** -/
def flagS : Stmt := .instr (.constN 130890 0) ;; .whileLtN 130890 130011 flagBody

/-- The registers of the flagging. -/
def FlRG (r : ℕ) : Prop := 130890 ≤ r ∧ r ≤ 130899

attribute [grind =] FlRG

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
theorem flagS_exec {g : GV} {c : Config} (hw : WordsBounded W c) (hG : GR g c)
    (hlt : ∀ v, v < g.μ → c.nmem (g.base 3 + v) < g.μ) (hW : g.END ≤ W) :
    runs P W flagS c (14 * g.μ + 3) c', WordsBounded W c' ∧
      PFr FlRG (fun a => g.base 48 ≤ a ∧ a < g.base 48 + g.μ) c c' ∧
      ∀ v, v < g.μ → c'.nmem (g.base 48 + v) =
        if c.nmem (g.base 36 + c.nmem (g.base 3 + v)) < 1 then c.nmem (g.base 48 + v) else 1 := by
  have hU := g.U_ge; have hE := g.END_eq; have b3 := g.base_eq 3; have b36 := g.base_eq 36
  have b48 := g.base_eq 48
  set Am : ℕ → Prop := fun a => g.base 48 ≤ a ∧ a < g.base 48 + g.μ with hAm
  unfold flagS
  have e1 := auto Exec.constN (P := P) hw 130890 0
  set c1 := { c with nreg := upd c.nreg 130890 0 } with hc1
  have f1 : PFr FlRG Am c c1 :=
    ⟨by grind, rfl, rfl, rfl, by grind⟩
  have hG1 : GR g c1 := auto hG.frame
  obtain ⟨c', k, e, hk', hw', hi', hn', hf', hm'⟩ := auto forN (P := P) (W := W)
    (ri := 130890) (rn := 130011) (body := flagBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130890 = j ∧ c'.nreg 130011 = g.μ ∧
      PFr FlRG Am c c' ∧
      ∀ v, v < g.μ → c'.nmem (g.base 48 + v) = if j ≤ v then c.nmem (g.base 48 + v) else
        if c.nmem (g.base 36 + c.nmem (g.base 3 + v)) < 1 then c.nmem (g.base 48 + v) else 1)
    g.μ 12 _
    (fun j c3 hj ⟨hw3, hi3, hn3, hf3, hm3⟩ => by
      have hG3 := hG.frame fun r hr => auto hf3.1 r
      have r33 := auto hG3.rbase 3; have r66 := auto hG3.rbase 36
      have r78 := auto hG3.rbase 48; have r1 := hG3.one
      have hlj := hlt j hj
      have ml : c3.nmem (g.base 3 + j) = c.nmem (g.base 3 + j) := auto hf3.2.2.2.2
      have mh : c3.nmem (g.base 36 + c.nmem (g.base 3 + j)) =
          c.nmem (g.base 36 + c.nmem (g.base 3 + j)) := auto hf3.2.2.2.2
      obtain ⟨c4, k4, e4, hk4, hw4, h93, h90, h4r, hm4, hrr4⟩ : runsEq P W (block [.addN 130891 130033 130890, .loadN 130892 130891,
            .addN 130891 130066 130892, .loadN 130893 130891]) c3 4 c4,
        WordsBounded W c4 ∧ c4.nreg 130893 = c.nmem (g.base 36 + c.nmem (g.base 3 + j)) ∧
          c4.nreg 130890 = j ∧ (agreesOn r c4 c3, ¬ FlRG r) ∧ c4.nmem = c3.nmem ∧
          sameRest c4 c3 := by
        exec_block
        · grind
        · config_simp; rw [r66, r33, hi3, ml]; omega
        grind
      have r1' : c4.nreg 130001 = 1 := by grind
      have r78' : c4.nreg 130078 = g.base 48 := by grind
      obtain ⟨c5, k5, e5, hk5, hw5, h5r, h590, hm5, hrr5⟩ : runs P W (.ifLtN 130893 130001 .skip (block [.addN 130891 130078 130890, .storeN 130891 130001])) c4 4 c5,
        WordsBounded W c5 ∧ (agreesOn r c5 c4, ¬ FlRG r) ∧
          c5.nreg 130890 = j ∧
          c5.nmem = (if c.nmem (g.base 36 + c.nmem (g.base 3 + j)) < 1 then c4.nmem else
            upd c4.nmem (g.base 48 + j) 1) ∧
          sameRest c5 c4 := by
        by_cases hp : c4.nreg 130893 < c4.nreg 130001
        · refine ⟨c4, 0 + 1, .ifLtN_true hp (.skip hw4), by omega, hw4, by omega, h90, ?_,
            rfl, rfl, rfl⟩
          grind
        · obtain ⟨c6, k6, e6, hk6, hw6, h6r, h690, hm6, hrr6, hrm6, ho6⟩ : runsEq P W (block [.addN 130891 130078 130890, .storeN 130891 130001]) c4 2 c6,
          WordsBounded W c6 ∧ (agreesOn r c6 c4, ¬ FlRG r) ∧
              c6.nreg 130890 = j ∧ c6.nmem = upd c4.nmem (g.base 48 + j) 1 ∧
              sameRest c6 c4 := by
            exec_block
            all_goals grind
          refine ⟨c6, k6 + 2, .ifLtN_false hp e6, by omega, hw6, h6r, h690, ?_, hrr6, hrm6, ho6⟩
          grind
      have e7 := auto Exec.addN (P := P) hw5 130890 130890 130001
      refine ⟨_, k4 + (k5 + 1), e4 ;; e5 ;; e7, by omega, e7.wb_right, ?_, ?_, ?_, ?_⟩
      · grind
      · grind
      · refine hf3.trans ⟨fun r hr => ?_, by grind,
          by grind, by grind, fun a ha => ?_⟩
        · simp only
          rw [auto Machine.upd_other, h5r r hr, h4r r hr]
        · rw [hm5, hm4]
          grind
      · intro v hv
        rw [hm5, hm4]
        grind)
    (j₀ := 0) ⟨e1.wb_right, by grind, hG1.rμ, f1, by grind⟩ (Nat.zero_le _)
  exact ⟨c', 1 + k, e1 ;; e, by omega, hw', hf', by grind⟩
