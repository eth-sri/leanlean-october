module

public import Chazelle.Auto
public import Chazelle.Core.ClusterSFacts

/-!
# WP-I, part 61: the registers of the split driver

`regsS` loads the registers of `SS.Regs (ssOf g)` from the global registers (a block of copies,
`2N`, and a loop of `L` steps for `bUP + L N` and `bUPT + L μ`) and zeroes the counter `130704`
of separator vertices.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

variable {c : Config}

/-- A block of register copies. -/
def copies (l : List (ℕ × ℕ)) : Stmt := block (l.map fun p => .copyN p.1 p.2)

/-- The copies of the driver registers (destination, source). -/
def regCopies : List (ℕ × ℕ) :=
  [(130320, 130073), (130321, 130030), (130322, 130059), (130323, 130070), (130324, 130017),
   (130325, 130058), (130326, 130085), (130327, 130085), (130328, 130014), (130345, 130017),
   (130601, 130033), (130602, 130084), (130603, 130070), (130604, 130017), (130605, 130036),
   (130606, 130074), (130607, 130078), (130608, 130011), (130620, 130084), (130632, 130041),
   (130633, 130047), (130634, 130056), (130635, 130059), (130636, 130058), (130650, 130075),
   (130651, 130073), (130652, 130074), (130653, 130078), (130654, 130030), (130655, 130059),
   (130674, 130016), (130675, 130011), (130680, 130037), (130682, 130014), (130692, 130069),
   (130694, 130067), (130695, 130068), (130696, 130023), (130697, 130021), (130698, 130039),
   (130700, 130076), (130704, 130009), (130880, 130009)]

/-- One step of the products `L N` and `L μ`. -/
def mulBody : Stmt := block [.addN 130327 130327 130014, .addN 130620 130620 130011,
  .addN 130880 130880 130001]

/-- **The driver registers.** -/
def regsS : Stmt := copies regCopies ;; .instr (.addN 130681 130014 130014) ;;
  .whileLtN 130880 130017 mulBody

/-- The registers written by `regsS`. -/
def RegRG (r : ℕ) : Prop := 130300 ≤ r ∧ r ≤ 130889

attribute [grind =] RegRG

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

/-- **A block of copies** with sources below `b ≤` destinations, destinations distinct. -/
theorem copies_exec (l : List (ℕ × ℕ)) {b : ℕ}
    (hsep : ∀ p ∈ l, p.2 < b ∧ b ≤ p.1) (hnd : (l.map Prod.fst).Nodup) :
    ∃ c', Exec P W (copies l) c c' l.length ∧ WordsBounded W c' ∧
      (∀ p ∈ l, c'.nreg p.1 = c.nreg p.2) ∧ (∀ r, (∀ p ∈ l, p.1 ≠ r) → c'.nreg r = c.nreg r) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  induction l generalizing c with
  | nil => exact ⟨c, .skip hw, hw, by grind, by omega, rfl, rfl, rfl, rfl⟩
  | cons p t ih =>
    have e1 := Exec.copyN (P := P) hw p.1 p.2
    set c1 := { c with nreg := upd c.nreg p.1 (c.nreg p.2) } with hc1
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨c', e', hw', h1, h2, hm, hr, hrm, ho⟩ := auto ih e1.wb_right
      _ hnd.2
    have hp := hsep p (List.mem_cons_self)
    refine ⟨c', ?_, hw', by grind, by grind, hm, hr, hrm, ho⟩
    · show Exec P W (.instr (.copyN p.1 p.2) ;; copies t) c c' (t.length + 1)
      rw [Nat.add_comm]; exact e1 ;; e'
    all_goals grind

set_option maxHeartbeats 4000000 in
/-- **The driver registers.** -/
theorem regsS_exec {g : GV} (hG : GR g c)
    (hW : g.END ≤ W) :
    runs P W regsS c (5 * g.L + 50) c', WordsBounded W c' ∧
      (ssOf g).Regs c' ∧ c'.nreg 130704 = 0 ∧ (agreesOn r c' c, ¬ RegRG r) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  have hU := g.U_ge; have hE := g.END_eq; have hLU := g.L_le_U
  have hLN : g.L * g.N ≤ g.L * g.U := auto Nat.mul_le_mul_left
  have hLμ : g.L * g.μ ≤ g.L * g.U := auto Nat.mul_le_mul_left
  unfold regsS
  obtain ⟨c1, e1, hw1, h1, h2, hm1⟩ := auto copies_exec (P := P) hw regCopies
    (b := 130300)
  have g1 : agreesOn r c1 c, r < 130300 := fun r hr =>
    h2 r fun p hp h => by have := ((show ∀ p ∈ regCopies, 130300 ≤ p.1 by decide) p hp); omega
  have hG1 : GR g c1 := auto hG.frame
  have cp : ∀ d s, (d, s) ∈ regCopies → c1.nreg d = c.nreg s := by grind
  have e2 := Exec.addN (P := P) hw1 130681 130014 130014 (by rw [hG1.rN]; omega)
  set c2 := { c1 with nreg := upd c1.nreg 130681 (c1.nreg 130014 + c1.nreg 130014) } with hc2
  have k12 : keeps c2 c1 [130681] := by grind
  have hG2 : GR g c2 := auto hG1.frame
  have h681 : c2.nreg 130681 = 2 * g.N := by
    simp only [c2, Machine.upd_same]; rw [hG1.rN]; ring
  obtain ⟨c3, k3, e3, hk3, ⟨hw3, h880, hL3, h327, h620⟩⟩ := auto forN (P := P) (W := W)
    (ri := 130880) (rn := 130017) (body := mulBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130880 = j ∧ c'.nreg 130017 = g.L ∧
      c'.nreg 130327 = g.A0 + 54 * g.U + g.L * g.U + j * g.N ∧
      c'.nreg 130620 = g.A0 + 54 * g.U + j * g.μ ∧
      keeps c' c2 [130327, 130620, 130880] ∧
      c'.nmem = c2.nmem ∧ sameRest c' c2)
    g.L 3 _
    (fun j c4 hj ⟨hw4, h4i, h4n, h4a, h4b, h4r, h4m, h4rr, h4rm, h4o⟩ => by
      have hμ4 : c4.nreg 130011 = g.μ := by rwd [h4r]; exact hG2.rμ
      have h14 : c4.nreg 130001 = 1 := by rwd [h4r]; exact hG2.one
      have hjN : (j + 1) * g.N ≤ g.L * g.N := auto Nat.mul_le_mul_right
      have hjμ : (j + 1) * g.μ ≤ g.L * g.μ := auto Nat.mul_le_mul_right
      rw [Nat.succ_mul] at hjN hjμ
      exec_block
      all_goals grind) ⟨e2.wb_right, by rw [auto k12, auto cp 130880 130009]; exact hG.zero,
      hG2.rL, by rw [auto k12, auto cp 130327 130085, hG.rUP]; ring,
      by rw [auto k12, auto cp 130620 130084, auto hG.rbase 54, g.base_eq]; ring,
      by omega, rfl, rfl, rfl, rfl⟩ (Nat.zero_le _)
  have kk3 : keeps c3 c1 [130327, 130620, 130880, 130681] :=
    by grind
  have R : ∀ d s, (d, s) ∈ regCopies → d ≠ 130327 → d ≠ 130620 → d ≠ 130880 → d ≠ 130681 →
      c3.nreg d = c.nreg s := by grind
  have hlen : regCopies.length = 43 := rfl
  refine ⟨c3, regCopies.length + (1 + k3), e1 ;; e2 ;; e3, by omega, hw3, ?_,
    by rw [auto R 130704 130009]; exact hG.zero,
    fun r hr => ?_, by grind⟩
  · refine ⟨by rwd [kk3, g1]; exact hG.one,
      by rwd [kk3, g1]; exact hG.zero,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [auto R 130320 130073, auto hG.rbase 43]; rfl
    · rw [auto R 130321 130030, auto hG.rbase 0]; rfl
    · rw [auto R 130322 130059, auto hG.rbase 29]; rfl
    · rw [auto R 130323 130070, auto hG.rbase 40]; rfl
    · rwd [R, hG.rL]; rfl
    · rw [auto R 130325 130058, auto hG.rbase 28]; rfl
    · rwd [R, hG.rUP]; rfl
    · rw [h327]; rfl
    · rwd [R, hG.rN]; rfl
    · rwd [R, hG.rL]; rfl
    · rw [auto R 130601 130033, auto hG.rbase 3]; rfl
    · rw [auto R 130602 130084, auto hG.rbase 54]; rfl
    · rw [auto R 130603 130070, auto hG.rbase 40]; rfl
    · rwd [R, hG.rL]; rfl
    · rw [auto R 130605 130036, auto hG.rbase 6]; rfl
    · rw [auto R 130606 130074, auto hG.rbase 44]; rfl
    · rw [auto R 130607 130078, auto hG.rbase 48]; rfl
    · rwd [R, hG.rμ]; rfl
    · grind [ssOf]
    · rw [auto R 130632 130041, auto hG.rbase 11]; rfl
    · rw [auto R 130633 130047, auto hG.rbase 17]; rfl
    · rw [auto R 130634 130056, auto hG.rbase 26]; rfl
    · rw [auto R 130635 130059, auto hG.rbase 29]; rfl
    · rw [auto R 130636 130058, auto hG.rbase 28]; rfl
    · rw [auto R 130650 130075, auto hG.rbase 45]; rfl
    · rw [auto R 130651 130073, auto hG.rbase 43]; rfl
    · rw [auto R 130652 130074, auto hG.rbase 44]; rfl
    · rw [auto R 130653 130078, auto hG.rbase 48]; rfl
    · rw [auto R 130654 130030, auto hG.rbase 0]; rfl
    · rw [auto R 130655 130059, auto hG.rbase 29]; rfl
    · rwd [R, hG.rs]; rfl
    · rwd [R, hG.rμ]; rfl
    · rw [auto R 130680 130037, auto hG.rbase 7]; rfl
    · grind [ssOf]
    · rwd [R, hG.rN]; rfl
    · rw [auto R 130692 130069, auto hG.rbase 39]; rfl
    · rw [auto R 130694 130067, auto hG.rbase 37]; rfl
    · rw [auto R 130695 130068, auto hG.rbase 38]; rfl
    · rwd [R, hG.rV]; rfl
    · rwd [R, hG.rO]; rfl
    · rw [auto R 130698 130039, auto hG.rbase 9]; rfl
    · rw [auto R 130700 130076, auto hG.rbase 46]; rfl
  · unfold RegRG at hr
    rwd [kk3]
    exact h2 r fun p hp h => by
      have := (show ∀ p ∈ regCopies, 130300 ≤ p.1 ∧ p.1 ≤ 130889 by decide) p hp; omega
