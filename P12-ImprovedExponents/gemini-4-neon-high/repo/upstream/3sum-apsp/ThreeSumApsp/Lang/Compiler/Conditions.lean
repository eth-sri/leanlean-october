module

public import ThreeSumApsp.Lang.Compiler.Expressions
public import ThreeSumApsp.Lang.RunsStayInLimits

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr)

variable {W : ℕ} {Z : Sizes W} {code rest : List Instr} {σ : State} {q pos l : ℕ}
  {m : ℤ → BitVec W} {a b : Expr}

theorem codeAt_after_pair (hcode : CodeAt code pos (compileExpr a 0 ++ compileExpr b 1 ++ rest)) :
    CodeAt code (pos + (a.size + b.size)) rest :=
  hcode.right.cast_pos (by rw [List.length_append, length_compileExpr, length_compileExpr])

theorem steps_pair (I : Framed Z σ q m)
    (hcode : CodeAt code pos (compileExpr a 0 ++ compileExpr b 1 ++ rest)) (hwa : a.width ≤ Z.F)
    (hwb : b.width ≤ Z.F) (hsa : a.Safe Z.lim σ) (hsb : b.Safe Z.lim σ) :
    ∃ m', Steps code (a.size + b.size) ⟨pos, m⟩ ⟨pos + (a.size + b.size), m'⟩ ∧
      m' (cT 0) = wd W (a.val σ) ∧ m' (cT 1) = wd W (b.val σ) ∧
      AgreeOutside (Scratch Z.F) m m' := by
  obtain ⟨va, Aa⟩ := effects_compileExpr_of_width I a 0 hwa hsa (by omega)
  have Aa' := Aa.mono temps_subset_scratch
  obtain ⟨vb, Ab⟩ := effects_compileExpr_of_width (I.same Aa') b 1 hwb hsb (by omega)
  have run := steps_straight _ pos m hcode.left
    (List.forall_mem_append.2 ⟨straight_compileExpr a 0, straight_compileExpr b 1⟩)
  rw [List.length_append, length_compileExpr, length_compileExpr, effects_append] at run
  exact ⟨_, run, Ab.read (by cells) va, vb, Aa'.trans (Ab.mono temps_subset_scratch)⟩

def Decides (code : List Instr) (F pos size l : ℕ) (m : ℤ → BitVec W) (p : Prop) : Prop :=
  ∃ (m' : ℤ → BitVec W) (n : ℕ), n ≤ size ∧ AgreeOutside (Scratch F) m m' ∧
    (p → Steps code n ⟨pos, m⟩ ⟨pos + size, m'⟩) ∧ (¬ p → Steps code n ⟨pos, m⟩ ⟨l, m'⟩)

theorem Decides.of_holds {F size : ℕ} {p : Prop} (h : Decides code F pos size l m p) (hp : p) :
    ∃ (m' : ℤ → BitVec W) (n : ℕ), n ≤ size ∧ AgreeOutside (Scratch F) m m' ∧
      Steps code n ⟨pos, m⟩ ⟨pos + size, m'⟩ :=
  let ⟨m', n, le, A, run, _⟩ := h; ⟨m', n, le, A, run hp⟩

theorem Decides.of_fails {F size : ℕ} {p : Prop} (h : Decides code F pos size l m p) (hp : ¬ p) :
    ∃ (m' : ℤ → BitVec W) (n : ℕ), n ≤ size ∧ AgreeOutside (Scratch F) m m' ∧
      Steps code n ⟨pos, m⟩ ⟨l, m'⟩ :=
  let ⟨m', n, le, A, _, run⟩ := h; ⟨m', n, le, A, run hp⟩

private theorem inRange_sub (Z : Sizes W) {x y : ℤ} (hx : |x| ≤ Z.lim.word)
    (hy : |y| ≤ Z.lim.word) : InRange W (x - y) ∧ InRange W (x - y - 1) := by
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (abs_le.1 hx) (abs_le.1 hy)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [Z.fits.word]

theorem decides_compileCond (I : Framed Z σ q m) (hσ : σ.Bounded Z.lim) (c : Cond)
    (hcode : CodeAt code pos (compileCond c l)) (hw : c.width ≤ Z.F) (hs : c.Safe Z.lim σ) :
    Decides code Z.F pos c.size l m (c.Holds σ) := by
  cases c with
  | lt a b =>
    obtain ⟨hwa, hwb⟩ := max_le_iff.1 hw; obtain ⟨hsa, hsb⟩ := hs
    obtain ⟨_, run₁, va, vb, A₁⟩ := steps_pair I hcode hwa hwb hsa hsb
    have rc := codeAt_after_pair hcode
    have run₄ := ((run₁.trans (steps_sub rc vb va)).trans
      (steps_sub rc.tail (Function.update_self _ _ _) (by cell_read using (I.rel.same A₁).one))).trans
      (steps_bltz rc.tail.tail (Function.update_self _ _ _)
        (inRange_sub Z (Expr.abs_val_le hσ b hsb) (Expr.abs_val_le hσ a hsa)).2)
    exact ⟨_, _, by rw [Cond.size], (A₁.update (by cells) _).update (by cells) _,
      run₄.branch (by simp [Cond.Holds]; omega) (by rw [Cond.size]; omega)⟩
  | eq a b =>
    obtain ⟨hwa, hwb⟩ := max_le_iff.1 hw; obtain ⟨hsa, hsb⟩ := hs
    have ha := Expr.abs_val_le hσ a hsa; have hb := Expr.abs_val_le hσ b hsb
    obtain ⟨_, run₁, va, vb, A₁⟩ := steps_pair I hcode hwa hwb hsa hsb
    have rc := codeAt_after_pair hcode
    have A₂ := A₁.update (a := cD) (by cells) (wd W (a.val σ - b.val σ))
    have run₃ := (run₁.trans (steps_sub rc va vb)).trans
      (steps_bltz rc.tail (Function.update_self _ _ _) (inRange_sub Z ha hb).1)
    by_cases hlt : a.val σ - b.val σ < 0
    · rw [if_pos hlt] at run₃
      exact ⟨_, _, by rw [Cond.size]; omega, A₂, fun h => absurd h (by simp [Cond.Holds]; omega), fun _ => run₃⟩
    rw [if_neg hlt] at run₃
    have run₄ := run₃.trans (steps_sub rc.tail.tail (by cell_read using (I.rel.same A₁).zero)
      (Function.update_self _ _ _))
    rw [zero_sub, neg_sub] at run₄
    have run₅ := run₄.trans (steps_bltz rc.tail.tail.tail (Function.update_self _ _ _)
      (inRange_sub Z hb ha).1)
    exact ⟨_, _, by rw [Cond.size], A₂.update (by cells) _,
      run₅.branch (by simp [Cond.Holds]; omega) (by rw [Cond.size]; omega)⟩

end Light.Compiler
