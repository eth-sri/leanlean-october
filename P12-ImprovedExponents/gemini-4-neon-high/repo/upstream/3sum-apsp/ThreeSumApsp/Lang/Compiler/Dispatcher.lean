module

public import ThreeSumApsp.Lang.Compiler.Cells

public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr)

variable {W : ℕ} {code : List Instr} {disp n : ℕ}

private theorem dispatcher_succ (n : ℕ) :
    dispatcher (n + 1) = dispatcher n ++ [.sub cRR cRR cONE, .bltz cRR n] := by
  simp [dispatcher, List.range_succ, List.flatMap_append]

theorem length_dispatcher (n : ℕ) : (dispatcher n).length = 2 * n := by
  simp [dispatcher, List.length_flatMap, Nat.mul_comm]

private theorem dispatcher_prefix {j n : ℕ} (h : j ≤ n) : dispatcher j <+: dispatcher n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (dispatcher_succ n ▸ List.prefix_append _ _)

theorem steps_dispatcher {r : ℕ} (hcode : CodeAt code disp (dispatcher n)) (hr : r < n)
    (hn : 2 * (n : ℤ) < (2 : ℤ) ^ W) (m : ℤ → BitVec W) (hone : m cONE = wd W 1)
    (hRR : m cRR = wd W r) :
    Steps code (2 * (r + 1)) ⟨disp, m⟩ ⟨r, Function.update m cRR (wd W (-1))⟩ := by
  have hpair : ∀ {j : ℕ} (hj : j < n) {v : ℤ}, InRange W (v - 1) →
      Steps code 2 ⟨disp + 2 * j, Function.update m cRR (wd W v)⟩
        ⟨if v - 1 < 0 then j else disp + 2 * (j + 1), Function.update m cRR (wd W (v - 1))⟩ :=
    fun {j} hj {v} hv => by
      have pc : CodeAt code disp (dispatcher j ++ [.sub cRR cRR cONE, .bltz cRR j]) :=
        dispatcher_succ j ▸ (dispatcher_prefix hj).trans hcode
      have pc := pc.right.cast_pos (by rw [length_dispatcher])
      have r₁ := steps_sub pc (Function.update_self cRR (wd W v) m) (by cell_read using hone)
      rw [Function.update_idem] at r₁
      exact r₁.trans (steps_bltz pc.tail (Function.update_self _ _ _) hv)
  have hfrom : ∀ k j, j + k < n →
      Steps code (2 * (k + 1)) ⟨disp + 2 * j, Function.update m cRR (wd W k)⟩
        ⟨j + k, Function.update m cRR (wd W (-1))⟩ := fun k => by
    induction k with
    | zero => intro j hj; simpa using hpair (by omega) (v := 0) (by constructor <;> omega)
    | succ k ih =>
      intro j hj
      have run := hpair (show j < n by omega) (v := k + 1) (by constructor <;> omega)
      rw [if_neg (by omega), add_sub_cancel_right] at run; rw [Nat.cast_succ]
      exact ((run.trans (ih (j + 1) (by omega))).cast_count (by ring)).cast_pos (by ring)
  have := hfrom r 0 (by omega)
  rwa [Nat.mul_zero, Nat.add_zero, Nat.zero_add, ← hRR, Function.update_eq_self] at this

end Light.Compiler
