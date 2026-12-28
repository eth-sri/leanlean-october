module

public import Chazelle.Auto
public import Chazelle.Core.ClusterPhase

/-!
# WP-I, part 13: a dart at every vertex

`firstStmt`: for `d = 0, …, N - 1`, `FIRST[VERT[d]] := d`.  Afterwards every vertex hit by the
tail array has its last dart recorded (`firstStmt_exec`): `FIRST[u] < N` and `VERT[FIRST[u]] = u`.

Registers: `130221` base of `VERT`, `130222` base of `FIRST`, `130223` `N`; scratch `130224`
(counter), `130225`, `130226`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

/-- One dart: `FIRST[VERT[d]] := d`. -/
def firstBody : Stmt := block [.addN 130225 130221 130224, .loadN 130226 130225,
  .addN 130225 130222 130226, .storeN 130225 130224, .addN 130224 130224 130001]

/-- **The first darts.** -/
def firstStmt : Stmt := .instr (.constN 130224 0) ;; .whileLtN 130224 130223 firstBody

/-- The registers written. -/
def FirstRG (r : ℕ) : Prop := 130224 ≤ r ∧ r ≤ 130226

attribute [grind =] FirstRG

section proofs

variable {P : Polygon} {W : ℕ}

/-- **The first darts**: if the tails of the `N` darts are below `nv` and every vertex `u < nv`
is a tail, then afterwards `FIRST[u] < N` and `VERT[FIRST[u]] = u` for all `u < nv`, in at most
`7 N + 3` steps, writing only `FIRST` (and the scratch registers). -/
theorem firstStmt_exec {c : Config} (hw : WordsBounded W c) (hone : c.nreg 130001 = 1)
    {bV bF N nv : ℕ} (hbV : c.nreg 130221 = bV) (hbF : c.nreg 130222 = bF) (hN : c.nreg 130223 = N)
    (hvlt : ∀ d, d < N → c.nmem (bV + d) < nv) (hsurj : ∀ u, u < nv → ∃ d, d < N ∧ c.nmem (bV + d) = u)
    (hdisj : bF + nv ≤ bV ∨ bV + N ≤ bF) (hwV : bV + N ≤ W) (hwF : bF + nv ≤ W) (hwN : N + 1 ≤ W) :
    runs P W firstStmt c (7 * N + 3) c', PFr FirstRG (fun a => bF ≤ a ∧ a < bF + nv) c c' ∧
      ∀ u, u < nv → c'.nmem (bF + u) < N ∧ c.nmem (bV + c'.nmem (bF + u)) = u := by
  have e0 := auto Exec.constN (P := P) hw 130224 0
  obtain ⟨c', k, e, hk, hw', hi', hn', hf', hI⟩ := auto forN (P := P) (W := W) (ri := 130224)
    (rn := 130223) (body := firstBody)
    (fun j c' => WordsBounded W c' ∧ c'.nreg 130224 = j ∧ c'.nreg 130223 = N ∧
      PFr FirstRG (fun a => bF ≤ a ∧ a < bF + nv) c c' ∧
      ∀ u, u < nv → (∃ d, d < j ∧ c.nmem (bV + d) = u) →
        c'.nmem (bF + u) < j ∧ c.nmem (bV + c'.nmem (bF + u)) = u)
    N 5 _
    (fun j c2 hj ⟨hw2, hi2, hn2, hf2, hI2⟩ => by
      have r1 := (hf2.1 _ (by grind)).trans hbV
      have r2 := (hf2.1 _ (by grind)).trans hbF
      have r3 := (hf2.1 _ (by grind)).trans hone
      have rv : c2.nmem (bV + j) = c.nmem (bV + j) := auto hf2.2.2.2.2
      exec_block
      · omega
      · grind
      · grind
      · refine ⟨le_refl _, ‹_›, by grind, by grind, ?_, ?_⟩
        · refine PFr.of_eq hf2 (fun r hr => ?_) fun a ha => ?_
          · grind
          · rw [r2, r1, hi2, rv, auto Machine.upd_other]
        grind) ⟨e0.wb_right, by simp, by simp [hN], PFr.nreg (PFr.refl c) fun r hr => by
      simp only [Machine.upd_apply]; unfold FirstRG at hr; split_ifs <;> omega,
      fun u hu ⟨d, hd, _⟩ => absurd hd (Nat.not_lt_zero d)⟩ (Nat.zero_le _)
  refine ⟨c', 1 + k, e0 ;; e, by omega, hf', by grind⟩
