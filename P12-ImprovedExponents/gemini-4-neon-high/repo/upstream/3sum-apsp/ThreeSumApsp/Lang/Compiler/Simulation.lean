module

public import ThreeSumApsp.Lang.Compiler.CallFrames
public import ThreeSumApsp.Lang.Compiler.Dispatcher

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr)

structure Setting (W : ℕ) extends Sizes W where
  P : Program
  code : List Instr
  bodyAt : ∀ (p : ℕ) (b : Stmt), P[p]? = some b → ∃ e, entry[p]? = some e ∧
    CodeAt code e (compileStmt toCodeLayout b e ++ epilogue toCodeLayout) ∧
    e + b.size F + epilogueSize ≤ disp
  dispatcherAt : CodeAt code disp (dispatcher disp)
  width : ∀ b ∈ P, b.width ≤ F

def stepsPerStep (n : ℕ) : ℕ := 2 * n

private theorem le_stepsPerStep_mul {a c n : ℕ} (h : a ≤ n) (hc : 1 ≤ c) :
    a ≤ stepsPerStep n * c :=
  (show a ≤ stepsPerStep n * 1 by rw [stepsPerStep]; omega).trans (Nat.mul_le_mul_left _ hc)

private theorem add_le_stepsPerStep_mul {a b c k n : ℕ} (h : a ≤ n) (hc : 1 ≤ c)
    (hb : b ≤ stepsPerStep n * k) : a + b ≤ stepsPerStep n * (c + k) :=
  Nat.mul_add _ c k ▸ Nat.add_le_add (le_stepsPerStep_mul h hc) hb

variable {W : ℕ} (S : Setting W)

structure Start (d : ℕ) (s : Stmt) (σ : State) (pos q : ℕ) (m : ℤ → BitVec W) : Prop
    extends Framed S.toSizes σ q m where
  codeAt : CodeAt S.code pos (compileStmt S.toCodeLayout s pos)
  below : pos + s.size S.F ≤ S.disp
  width : s.width ≤ S.F
  bounded : σ.Bounded S.lim
  room : q + S.F + (S.F + 1) * (S.lim.depth - d) ≤ S.Q

structure Finished (s : Stmt) (σ' : State) (c pos q : ℕ) (m m' : ℤ → BitVec W) (n : ℕ) : Prop where
  run : Steps S.code n ⟨pos, m⟩ ⟨pos + s.size S.F, m'⟩
  le : n ≤ stepsPerStep S.disp * c
  rel : Rel S.toSizes σ' q m'
  agree : AgreeOutside (Writable S.toSizes q) m m'

def Simulates (d : ℕ) (s : Stmt) (σ σ' : State) (c : ℕ) : Prop :=
  ∀ (pos q : ℕ) (m : ℤ → BitVec W), Start S d s σ pos q m →
    ∃ (m' : ℤ → BitVec W) (n : ℕ), Finished S s σ' c pos q m m' n

variable {S} {d pos q : ℕ} {s : Stmt} {σ σ' : State} {m : ℤ → BitVec W}

private theorem Start.sub (B : Start S d s σ pos q m) {t : Stmt} {pos' : ℕ} {m' : ℤ → BitVec W}
    (hcode : CodeAt S.code pos' (compileStmt S.toCodeLayout t pos'))
    (hpos : pos' + t.size S.F ≤ S.disp) (hw : t.width ≤ S.F) (hσ : σ'.Bounded S.lim)
    (R : Rel S.toSizes σ' q m') : Start S d t σ' pos' q m' :=
  ⟨⟨R, B.low, B.high⟩, hcode, hpos, hw, hσ, B.room⟩

private theorem Start.test (B : Start S d s σ pos q m) {c : Cond} {l : ℕ}
    (hcode : CodeAt S.code pos (compileCond c l)) (hw : c.width ≤ S.F) (hs : c.Safe S.lim σ) :
    Decides S.code S.F pos c.size l m (c.Holds σ) :=
  decides_compileCond B.toFramed B.bounded c hcode hw hs

theorem sim (S : Setting W) {c : ℕ} (h : Exec S.lim S.P d s σ σ' c) :
    Simulates S d s σ σ' c := by
  induction h with
  | skip =>
    exact fun _ _ m B => ⟨m, 0, Steps.refl _, Nat.zero_le _, B.rel, AgreeOutside.refl _ m⟩
  | @set d σ x e hs =>
    intro pos q m B
    obtain ⟨hx, he⟩ := max_le_iff.1 B.width
    have hpos : pos + (e.size + 2) ≤ S.disp := B.below
    obtain ⟨val, A⟩ := effects_compileExpr_of_width B.toFramed e 0 he hs (by omega)
    have A₁ := A.mono temps_subset_scratch
    have run₁ := steps_straight _ pos m B.codeAt.left (straight_compileExpr e 0)
    rw [length_compileExpr] at run₁
    obtain ⟨m₂, run₂, R₂, A₂⟩ := steps_setVar (B.toFramed.same A₁) hx
      (B.codeAt.right.cast_pos (by rw [length_compileExpr])) val (by cells)
    exact ⟨m₂, _, (run₁.trans run₂).cast_pos (by rw [Stmt.size, Nat.add_assoc]),
      le_stepsPerStep_mul (by omega) (by omega), R₂, (A₁.mono scratch_subset_writable).trans A₂⟩
  | @store d σ a e hsa hse haddr =>
    intro pos q m B
    obtain ⟨ha, he⟩ := max_le_iff.1 B.width
    have hpos : pos + (a.size + e.size + 1) ≤ S.disp := B.below
    obtain ⟨_, run₁, va, ve, A₁⟩ := steps_pair B.toFramed B.codeAt ha he hsa hse
    have run₂ := run₁.trans (steps_store (codeAt_after_pair B.codeAt) va (S.inRange_addr haddr))
    rw [ve] at run₂
    exact ⟨_, _, run₂.cast_pos (by rw [Stmt.size, Nat.add_assoc]),
      le_stepsPerStep_mul (by omega) (by omega), (B.rel.same A₁).setMem B.low haddr _,
      (A₁.mono scratch_subset_writable).update (mem_writable_of_addr haddr) _⟩
  | @seq d σ σ₁ σ₂ s₁ s₂ c₁ c₂ h₁ _ ih₁ ih₂ =>
    intro pos q m B
    obtain ⟨hw₁, hw₂⟩ := max_le_iff.1 B.width
    have hpos : pos + (s₁.size S.F + s₂.size S.F) ≤ S.disp := B.below
    obtain ⟨_, n₁, run₁, le₁, R₁, A₁⟩ := ih₁ _ _ _ (B.sub B.codeAt.left (by omega) hw₁ B.bounded B.rel)
    obtain ⟨m₂, n₂, run₂, le₂, R₂, A₂⟩ := ih₂ _ _ _
      (B.sub (B.codeAt.right.cast_pos (by rw [length_compileStmt])) (by omega) hw₂ (h₁.bounded B.bounded) R₁)
    exact ⟨m₂, n₁ + n₂, (run₁.trans run₂).cast_pos (by rw [Stmt.size, Nat.add_assoc]),
      Nat.mul_add _ c₁ c₂ ▸ Nat.add_le_add le₁ le₂, R₂, A₁.trans A₂⟩
  | @iteTrue d σ σ' c s₁ s₂ k hs holds _ ih =>
    intro pos q m B
    obtain ⟨hwc, hw₁, -⟩ := by simpa only [Stmt.width, max_le_iff] using B.width
    have hc := B.codeAt; rw [compileStmt] at hc
    have hpos : pos + (c.size + s₁.size S.F + 1 + s₂.size S.F) ≤ S.disp := B.below
    obtain ⟨_, n₀, le₀, A₀, run₀⟩ := (B.test hc.left.left.left hwc hs).of_holds holds
    obtain ⟨m₁, n₁, run₁, le₁, R₁, A₁⟩ := ih _ _ _
      (B.sub (hc.left.left.right.cast_pos (by simp +arith [length_compileCond])) (by omega) hw₁ B.bounded (B.rel.same A₀))
    have run₂ := (run₀.trans run₁).trans
      (steps_jump (hc.left.right.cast_pos (by simp +arith [length_compileCond, length_compileStmt])) R₁.neg S.inRange_neg_one)
    exact ⟨m₁, n₀ + 1 + n₁, (run₂.cast_count (by omega)).cast_pos (by rw [Stmt.size]; omega),
      add_le_stepsPerStep_mul (by omega) (by omega) le₁, R₁, (A₀.mono scratch_subset_writable).trans A₁⟩
  | @iteFalse d σ σ' c s₁ s₂ k hs fails _ ih =>
    intro pos q m B
    obtain ⟨hwc, -, hw₂⟩ := by simpa only [Stmt.width, max_le_iff] using B.width
    have hc := B.codeAt; rw [compileStmt] at hc
    have hpos : pos + (c.size + s₁.size S.F + 1 + s₂.size S.F) ≤ S.disp := B.below
    obtain ⟨_, n₀, le₀, A₀, run₀⟩ := (B.test hc.left.left.left hwc hs).of_fails fails
    obtain ⟨m₁, n₁, run₁, le₁, R₁, A₁⟩ := ih _ _ _
      (B.sub (hc.right.cast_pos (by simp +arith [length_compileCond, length_compileStmt])) (by omega) hw₂ B.bounded (B.rel.same A₀))
    exact ⟨m₁, n₀ + n₁, (run₀.trans run₁).cast_pos (by rw [Stmt.size]; omega),
      add_le_stepsPerStep_mul (by omega) (by omega) le₁, R₁, (A₀.mono scratch_subset_writable).trans A₁⟩
  | @whileFalse d σ c s hs fails =>
    intro pos q m B
    obtain ⟨hwc, -⟩ := max_le_iff.1 B.width
    have hc := B.codeAt; rw [compileStmt] at hc
    have hpos : pos + (c.size + s.size S.F + 1) ≤ S.disp := B.below
    obtain ⟨m₀, n₀, le₀, A₀, run₀⟩ := (B.test hc.left.left hwc hs).of_fails fails
    exact ⟨m₀, n₀, run₀.cast_pos (by rw [Stmt.size]; omega),
      le_stepsPerStep_mul (by omega) (by omega), B.rel.same A₀, A₀.mono scratch_subset_writable⟩
  | @whileTrue d σ σ₁ σ₂ c s k₁ k₂ hs holds h₁ _ ih₁ ih₂ =>
    intro pos q m B
    obtain ⟨hwc, hw⟩ := max_le_iff.1 B.width
    have hc := B.codeAt; rw [compileStmt] at hc
    have hpos : pos + (c.size + s.size S.F + 1) ≤ S.disp := B.below
    obtain ⟨_, n₀, le₀, A₀, run₀⟩ := (B.test hc.left.left hwc hs).of_holds holds
    obtain ⟨_, n₁, run₁, le₁, R₁, A₁⟩ := ih₁ _ _ _
      (B.sub (hc.left.right.cast_pos (by simp +arith [length_compileCond])) (by omega) hw B.bounded (B.rel.same A₀))
    have run₂ := (run₀.trans run₁).trans
      (steps_jump (hc.right.cast_pos (by simp +arith [length_compileCond, length_compileStmt])) R₁.neg S.inRange_neg_one)
    obtain ⟨m₃, n₃, run₃, le₃, R₃, A₃⟩ := ih₂ _ _ _
      (B.sub B.codeAt B.below B.width (h₁.bounded B.bounded) R₁)
    exact ⟨m₃, n₀ + 1 + n₁ + n₃, (run₂.trans run₃).cast_count (by omega),
      Nat.mul_add _ _ k₂ ▸ Nat.add_le_add (add_le_stepsPerStep_mul (by omega) (by omega) le₁) le₃,
      R₃, ((A₀.mono scratch_subset_writable).trans A₁).trans A₃⟩
  | @call d σ σ' p args x body k hsa hp hd _ ih =>
    intro pos q m B
    obtain ⟨hx, hlen, hwa⟩ := by simpa only [Stmt.width, max_le_iff, maxOf_le_iff, Nat.succ_le_iff] using B.width
    obtain ⟨e, he, procCode, hend⟩ := S.bodyAt p body hp
    have hc := B.codeAt; rw [compileStmt, callCode] at hc
    have hpos : pos + (callSize S.F args + 2) ≤ S.disp := B.below
    have hq := B.low
    have hroom : q + S.F + 1 + S.F + (S.F + 1) * (S.lim.depth - (d + 1)) ≤ S.Q := by
      have := B.room; rw [show S.lim.depth - d = S.lim.depth - (d + 1) + 1 by omega, Nat.mul_succ] at this; omega
    -- enter
    have jumpCode : CodeAt S.code (pos + (argsSize args + (2 * S.F + 4))) [.bltz cNEG e] := by
      have := hc.left.right.cast_pos (pos' := pos + (argsSize args + (2 * S.F + 4)))
        (by simp +arith [List.length_append, length_argsCode, length_newFrame])
      rwa [List.getD_eq_getElem?_getD, he, Option.getD_some] at this
    obtain ⟨vals, A⟩ := effects_argsCode B.toFramed args 0 hwa hsa (by omega)
    have A₁' := A.mono temps_subset_scratch
    obtain ⟨R₁, hret, A₁''⟩ := effects_newFrame (B.toFramed.same A₁')
      ((Nat.le_add_right _ _).trans hroom) args (by simpa using vals) (ret := pos + callSize S.F args) (by omega)
    have run₁' := steps_straight _ pos m hc.left.left
      (List.forall_mem_append.2 ⟨straight_argsCode _ _, straight_newFrame _ _ _⟩)
    rw [effects_append, List.length_append, length_argsCode, length_newFrame] at run₁'
    have run₁ := (run₁'.trans (steps_jump jumpCode R₁.neg S.inRange_neg_one)).cast_count
      (n' := callSize S.F args) (by simp [callSize]; omega)
    have A₁ : AgreeOutside (Writable S.toSizes (q + S.F)) m _ := (A₁'.mono scratch_subset_writable).trans A₁''
    -- body
    obtain ⟨m₂, n₂, run₂, le₂, R₂, A₂⟩ := ih e (q + S.F + 1) _
      ⟨⟨R₁, by omega, by omega⟩, procCode.left, by omega, S.width body (List.mem_of_getElem? hp),
        bounded_callFrame B.bounded args hsa, hroom⟩
    have hret₂ := A₂.read (a := cStack (q + S.F)) (by cells) hret
    -- leave
    have epCode := procCode.right.cast_pos (by rw [length_compileStmt])
    have hN := S.offsets_le; have hF : 0 < S.F := Nat.zero_lt_of_lt hx
    have rl₁ := steps_load (i := cRET) epCode R₂.fp (S.inRange_stack (by omega))
    rw [R₂.loc 0 hF] at rl₁
    have Al₁ := (AgreeOutside.refl (Scratch S.F) m₂).update (a := cRET) (by cells) (wd W (σ'.loc 0))
    have rl₂ := rl₁.trans (steps_add epCode.tail (R₂.same Al₁).fp ((R₂.same Al₁).pool 2 (by omega)))
    rw [cStack_succ_add] at rl₂
    have Al₂ := Al₁.update (a := cADDR) (by cells) (wd W (cStack (q + S.F)))
    have rl₃ := rl₂.trans (steps_load epCode.tail.tail (Function.update_self _ _ _) (S.inRange_stack (by omega)))
    rw [Al₂.read (by cells) hret₂] at rl₃
    have Al₃ := Al₂.update (a := cRR) (by cells) (wd W ↑(pos + callSize S.F args))
    have rl₄ := rl₃.trans (steps_add epCode.tail.tail.tail (R₂.same Al₃).fp ((R₂.same Al₃).pool _ hN))
    rw [Nat.add_assoc q, cStack_add] at rl₄
    have run₃ := (rl₄.trans (steps_jump epCode.tail.tail.tail.tail (by cell_read using (R₂.same Al₃).neg) S.inRange_neg_one)).trans
      (steps_dispatcher (r := pos + callSize S.F args) S.dispatcherAt (by omega) S.fits.pool_lt _
        (by cell_read using (R₂.same Al₃).one) (by cell_read))
    have A₃ : AgreeOutside (insert cFP (Scratch S.F)) _ _ :=
      ((Al₃.mono (by cells)).update (a := cFP) (by cells) (wd W (cStack q))).update (a := cRR) (by cells) (wd W (-1))
    -- store result
    have Aall : AgreeOutside (Writable S.toSizes (q + S.F)) m _ :=
      (A₁.trans (A₂.mono (writable_subset_writable (by omega)))).trans
        (A₃.mono (Set.insert_subset (by cells) scratch_subset_writable))
    have I₃ : Framed S.toSizes ⟨σ.loc, σ'.mem⟩ q _ := ⟨R₂.of_agreeOutside A₃ (by cells) (by cell_read)
      (fun y hy => Aall.read (by cells) (B.rel.loc y hy)) fun a ha => A₃.read (by cells) (R₂.mem a ha), hq, B.high⟩
    obtain ⟨m₄, run₄, R₄, A₄⟩ := steps_setVar I₃ hx
      (hc.right.cast_pos (pos' := pos + callSize S.F args)
        (by simp +arith [List.length_append, length_argsCode, length_newFrame, callSize])) (by cell_read) (by cells)
    exact ⟨m₄, _, (((run₁.trans run₂).trans run₃).trans run₄).cast_pos (by rw [Stmt.size, Nat.add_assoc]),
      by rw [Nat.mul_add (stepsPerStep S.disp), Nat.mul_add (stepsPerStep S.disp)]
         have : stepsPerStep S.disp * 2 = 4 * S.disp := by rw [stepsPerStep]; omega
         omega,
      R₄, (Aall.mono (writable_subset_writable (by omega))).trans A₄⟩

end Light.Compiler
