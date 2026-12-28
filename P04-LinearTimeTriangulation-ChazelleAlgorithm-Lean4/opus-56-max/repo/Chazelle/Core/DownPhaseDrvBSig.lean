module

public import Chazelle.Core.BruteSig
public import Chazelle.Core.DownPhaseDrvRLib

/-!
# Down-phase base (D9), RAM: sign tests on points held in register triples

The host points of a region are symbolic points of `Q` whose kind (vertex or edge point) is known
only at run time; the base keeps them in register triples `x, x + 1, x + 2` in the layout of the
sign kernel (`SymPtIn`: kind `0` vertex / `1` edge point, then the indices).

* `tstR op x y z d`: copies the three triples into the kernel's input registers, runs the sign
  kernel `SignK.signProg` (test `op`) and copies the answer bit into `d` (`tstR_exec`: at most `245`
  steps, writes only the kernel's registers `10000 … 10499` and `d`).
* `symPtIn_copy`: a triple copied register by register holds the same symbolic point.
-/

namespace Chazelle.Core.DrvB

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

variable {c c' c₁ c₂ c₃ : Config} {x s op y z d : ℕ} {p s₁ s₂ s₃ : SymPt} {B B' : ℕ → Bool}

/-- A triple copied register by register holds the same symbolic point. -/
theorem symPtIn_copy (h : c.SymPtIn x p)
    (h0 : c'.nreg s = c.nreg x) (h1 : c'.nreg (s + 1) = c.nreg (x + 1))
    (h2 : c'.nreg (s + 2) = c.nreg (x + 2)) : c'.SymPtIn s p := by
  cases p with
  | vtx i => grind [Config.SymPtIn]
  | onEdge e hh => grind [Config.SymPtIn]

/-- Register frames compose. -/
theorem fbTrans (h₁ : FrameB B c₁ c₂) (h₂ : FrameB B c₂ c₃) :
    FrameB B c₁ c₃ :=
  (by grind)

/-- A register frame for fewer registers is one for more. -/
theorem fbMono (h : FrameB B c c')
    (hB : ∀ r, B r = true → B' r = true) : FrameB B' c c' :=
  by grind

/-- Copy a register triple into the kernel registers from `s`. -/
def ldP (s x : ℕ) : List Instr := [.copyN s x, .copyN (s + 1) (x + 1), .copyN (s + 2) (x + 2)]

/-- **A sign test on three points held in register triples**, answer bit into `d`. -/
def tstR (op x y z d : ℕ) : Stmt :=
  block (ldP 10000 x ++ ldP 10003 y ++ ldP 10006 z ++ [.constN 10009 op]) ;;
    signProg ;; .instr (.copyN d 10010)

/-- A register triple outside the kernel's registers. -/
def OutK (x : ℕ) : Prop := x + 3 ≤ 10000 ∨ 10500 ≤ x

attribute [grind =] OutK

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 2000000 in
/-- **A sign test on register triples** (at most `245` steps). -/
theorem tstR_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (hop : op ≤ 3)
    (hx : OutK x) (hy : OutK y) (hz : OutK z) (c : Config) (hw : WordsBounded W c)
 (i₁ : c.SymPtIn x s₁) (i₂ : c.SymPtIn y s₂) (i₃ : c.SymPtIn z s₃)
    (l₁ : s₁.Lt P.n) (l₂ : s₂.Lt P.n) (l₃ : s₃.Lt P.n) :
    runs P W (tstR op x y z d) c 245 c', FrameB (Brute.Bt d) c c' ∧
      c'.nreg d ≤ 1 ∧
      (c'.nreg d = 1 ↔ SignTest op (s₁.eval P.sheared) (s₂.eval P.sheared) (s₃.eval P.sheared)) := by
  unfold OutK at hx hy hz
  have hop' : op ≤ W := by omega
  -- the loads
  obtain ⟨c₁, k₁, e₁, hk₁, q₁, q₂, q₃, q₉, hf₁⟩ : runsEq P W (block (ldP 10000 x ++
      ldP 10003 y ++ ldP 10006 z ++ [.constN 10009 op])) c 10 c₁,
    c₁.SymPtIn 10000 s₁ ∧ c₁.SymPtIn 10003 s₂ ∧ c₁.SymPtIn 10006 s₃ ∧ c₁.nreg 10009 = op ∧
      FrameB Bk c c₁ := by
    obtain ⟨c₁, k₁, e₁, hk₁, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, fr⟩ :
        runsEq P W (block (ldP 10000 x ++ ldP 10003 y ++ ldP 10006 z ++
          [.constN 10009 op])) c 10 c₁,
          c₁.nreg 10000 = c.nreg x ∧ c₁.nreg 10001 = c.nreg (x + 1) ∧
        c₁.nreg 10002 = c.nreg (x + 2) ∧ c₁.nreg 10003 = c.nreg y ∧
        c₁.nreg 10004 = c.nreg (y + 1) ∧ c₁.nreg 10005 = c.nreg (y + 2) ∧
        c₁.nreg 10006 = c.nreg z ∧ c₁.nreg 10007 = c.nreg (z + 1) ∧
        c₁.nreg 10008 = c.nreg (z + 2) ∧ c₁.nreg 10009 = op ∧
        (agreesOn r c₁ c, (r < 10000 ∨ 10010 ≤ r)) ∧
        c₁.rreg = c.rreg ∧ c₁.nmem = c.nmem ∧ c₁.rmem = c.rmem ∧ c₁.output = c.output := by
      simp only [ldP, List.cons_append, List.nil_append]
      exec_block
      · omega
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;>
          (try intro r hr) <;> config_simp <;>
          (try simp only [Machine.upd_apply]) <;> (try split_ifs) <;> (try omega) <;>
          (repeat rw [ite_eq_right (by omega)])
    refine ⟨c₁, k₁, e₁, hk₁, symPtIn_copy i₁ r0 r1 r2, symPtIn_copy i₂ r3 r4 r5,
      symPtIn_copy i₃ r6 r7 r8, r9, ⟨fun r hr => ?_, fun r _ => by rw [fr.2.1], fr.2.2.1,
      fr.2.2.2.1, fr.2.2.2.2⟩⟩
    · have : r < 10000 ∨ 10500 ≤ r := by unfold Bk at hr; simp at hr; omega
      exact fr.1 r (by omega)
  have i₁' := i₁
  -- the kernel
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, b₂, s₂'⟩ := sig_exec (P := P) c₁ e₁.wb_right hG hW
    (by omega) l₁ l₂ l₃ q₁ q₂ q₃
  rw [q₉] at s₂'
  -- the answer
  have e₃ := Exec.copyN (P := P) e₂.wb_right d 10010
  set c₃ : Config := { c₂ with nreg := upd c₂.nreg d (c₂.nreg 10010) } with hc₃
  refine ⟨c₃, k₁ + (k₂ + 1), e₁ ;; e₂ ;; e₃, by omega, ?_, by grind,
    by grind⟩
  grind
