module

public import ThreeSumApsp.Lang.Compiler.ProgramCode

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

variable {W F N : ℕ} {m : ℤ → BitVec W}

private theorem effects_headStraight (m : ℤ → BitVec W) :
    effects headStraight m =
      Function.update (Function.update (Function.update m cONE (wd W 1)) cZERO (wd W 0)) cNEG (wd W (-1)) := by
  simp only [headStraight, effects_cons, effects_nil]
  rw [effect_one, effect_sub cZERO (by cell_read) (by cell_read),
    effect_sub cNEG (by cell_read) (by cell_read)]; rfl

private theorem agreeOutside_poolCode (N : ℕ) (m : ℤ → BitVec W) :
    AgreeOutside (Pool N) m (effects (poolCode N) m) :=
  agreeOutside_effects (l := poolCode N)
    (List.forall_mem_cons.2 ⟨by show cPool 0 ∈ Pool N; cells,
      List.forall_mem_map.2 fun n hn => by have := List.mem_range.1 hn; show cPool (n + 1) ∈ Pool N; cells⟩) m

private theorem effects_poolCode (hone : m cONE = wd W 1) (N : ℕ) :
    ∀ n ≤ N, effects (poolCode N) m (cPool n) = wd W n := by
  induction N with
  | zero =>
    intro n hn; obtain rfl : n = 0 := by omega
    simp only [poolCode, List.range_zero, List.map_nil, effects_cons, effects_nil]
    rw [effect_sub _ hone hone, Function.update_self]; rfl
  | succ N ih =>
    intro n hn
    rw [show poolCode (N + 1) = poolCode N ++ [.add (cPool (N + 1)) (cPool N) cONE] by simp [poolCode, List.range_succ],
      effects_append, effects_cons, effects_nil,
      effect_add _ (ih N le_rfl) ((agreeOutside_poolCode N m).read (by cells) hone)]
    obtain rfl | hlt := hn.eq_or_lt
    · rw [Function.update_self]; push_cast; rfl
    · rw [Function.update_of_ne (by cells), ih n (by omega)]

private def poolMem (N : ℕ) (m : ℤ → BitVec W) : ℤ → BitVec W :=
  effects (poolCode N) (effects headStraight m)

private theorem agreeOutside_poolMem (N : ℕ) (m : ℤ → BitVec W) :
    AgreeOutside (Constants N) m (poolMem N m) := by
  refine AgreeOutside.trans_union ?_ (agreeOutside_poolCode N _)
  rw [effects_headStraight]
  exact (((AgreeOutside.refl _ m).update (by simp) _).update (by simp) _).update (by simp) _

private theorem poolMem_consts (N : ℕ) (m : ℤ → BitVec W) :
    poolMem N m cONE = wd W 1 ∧ poolMem N m cZERO = wd W 0 ∧ poolMem N m cNEG = wd W (-1) := by
  have keep := agreeOutside_poolCode N (effects headStraight m)
  exact ⟨keep.read (by cells) (by rw [effects_headStraight]; cell_read),
    keep.read (by cells) (by rw [effects_headStraight]; cell_read),
    keep.read (by cells) (by rw [effects_headStraight]; cell_read)⟩

private theorem poolMem_pool (m : ℤ → BitVec W) {n : ℕ} (hn : n ≤ N) :
    poolMem N m (cPool n) = wd W n :=
  effects_poolCode (by rw [effects_headStraight]; cell_read) N n hn

private theorem writesIn_zeroCode (F : ℕ) : ∀ i ∈ zeroCode F, WritesIn (MainFrame F) i :=
  List.forall_mem_map.2 fun x hx => by have := List.mem_range.1 hx; show cStack (mainFrame + x) ∈ MainFrame F; cells

private theorem effects_zeroCode (hone : m cONE = wd W 1) (F : ℕ) :
    ∀ x < F, effects (zeroCode F) m (cStack (mainFrame + x)) = wd W 0 := by
  induction F with
  | zero => exact fun x hx => absurd hx x.not_lt_zero
  | succ F ih =>
    intro x hx
    have hone' := (agreeOutside_effects (writesIn_zeroCode F) m).read (by cells) hone
    rw [show zeroCode (F + 1) = zeroCode F ++ [.sub (cStack (mainFrame + F)) cONE cONE] by simp [zeroCode, List.range_succ],
      effects_append, effects_cons, effects_nil, effect_sub _ hone' hone']
    obtain rfl | hlt := (Nat.lt_succ_iff.1 hx).eq_or_lt
    · rw [Function.update_self]; rfl
    · rw [Function.update_of_ne (by cells), ih x hlt]

private theorem agreeOutside_frameCode (h3 : 3 ≤ F) (m : ℤ → BitVec W) :
    AgreeOutside ({cFP} ∪ MainFrame F) m (effects (frameCode F) m) :=
  agreeOutside_effects (l := frameCode F) (List.forall_mem_cons.2 ⟨by simp [WritesIn],
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x hx => by
        have := List.mem_range.1 hx; show cStack (mainFrame + x) ∈ _; cells,
      List.forall_mem_cons.2 ⟨by show cStack (mainFrame + 1) ∈ _; cells,
        List.forall_mem_singleton.2 (by show cStack (mainFrame + 2) ∈ _; cells)⟩⟩⟩) m

private theorem effects_frameCode {i j : ℤ} (hzero : m cZERO = wd W 0)
    (hpool : m (cPool (2 * mainFrame)) = wd W (2 * mainFrame : ℕ)) (hi : m cARG1 = wd W i)
    (hj : m cARG2 = wd W j) (F : ℕ) :
    effects (frameCode F) m =
      Function.update (Function.update
        (effects (zeroCode F) (Function.update m cFP (wd W (cStack mainFrame))))
        (cStack (mainFrame + 1)) (wd W i)) (cStack (mainFrame + 2)) (wd W j) := by
  have read (a : ℤ) (ha : a ∉ MainFrame F) (hfp : a ≠ cFP) :
      effects (zeroCode F) (Function.update m cFP (wd W (cStack mainFrame))) a = m a :=
    ((agreeOutside_effects (writesIn_zeroCode F) _).cell ha).trans (Function.update_of_ne hfp _ _)
  have zero := (read cZERO (by cells) (by cells)).trans hzero
  have arg1 := (read cARG1 (by cells) (by cells)).trans hi
  have arg2 := (read cARG2 (by cells) (by cells)).trans hj
  simp only [frameCode, effects_cons, effects_append, effects_nil]
  rw [effect_sub cFP hzero hpool, show (0 : ℤ) - (2 * mainFrame : ℕ) = cStack mainFrame from rfl,
    effect_add _ arg1 zero, add_zero,
    effect_add _ (by cell_read using arg2) (by cell_read using zero), add_zero]

def startMem (F N : ℕ) (m : ℤ → BitVec W) : ℤ → BitVec W :=
  effects (startStraight F N) (effects headStraight m)

theorem agreeOutside_startMem (h3 : 3 ≤ F) (N : ℕ) (m : ℤ → BitVec W) :
    AgreeOutside (Constants N ∪ ({cFP} ∪ MainFrame F)) m (startMem F N m) := by
  rw [startMem, startStraight, effects_append]
  exact (agreeOutside_poolMem N m).trans_union (agreeOutside_frameCode h3 _)

theorem rel_startMem (Z : Sizes W) (h3 : 3 ≤ Z.F) (hpool : 2 * mainFrame ≤ Z.disp) {μ : ℕ → ℤ}
    {i j : ℤ} (hm : ∀ a < Z.lim.space, m (a : ℤ) = wd W (μ a)) (hi : m cARG1 = wd W i)
    (hj : m cARG2 = wd W j) :
    Rel Z ⟨frame [0, i, j], μ⟩ mainFrame (startMem Z.F Z.disp m) := by
  obtain ⟨one, zero, neg⟩ := poolMem_consts Z.disp m
  have keep₁ := agreeOutside_poolMem Z.disp m
  have keep₂ := agreeOutside_frameCode h3 (poolMem Z.disp m)
  have written := effects_frameCode zero (poolMem_pool m hpool) (keep₁.read (by cells) hi)
    (keep₁.read (by cells) hj) Z.F
  have zeros (x : ℕ) (hx : x < Z.F) (h1 : x ≠ 1) (h2 : x ≠ 2) :
      effects (frameCode Z.F) (poolMem Z.disp m) (cStack (mainFrame + x)) = wd W 0 := by
    rw [written, Function.update_of_ne (by cells), Function.update_of_ne (by cells)]
    exact effects_zeroCode (by cell_read using one) Z.F x hx
  rw [show startMem Z.F Z.disp m = effects (frameCode Z.F) (poolMem Z.disp m) from effects_append _ _ _]
  exact {
    one := keep₂.read (by cells) one, zero := keep₂.read (by cells) zero, neg := keep₂.read (by cells) neg
    pool := fun n hn => keep₂.read (by cells) (poolMem_pool m hn)
    fp := by rw [written, Function.update_of_ne (by cells), Function.update_of_ne (by cells),
      (agreeOutside_effects (writesIn_zeroCode Z.F) _).cell (by cells), Function.update_self]
    loc := fun x hx => match x with
      | 0 => zeros 0 hx (by omega) (by omega)
      | 1 => by rw [written, Function.update_of_ne (by cells)]; exact Function.update_self ..
      | 2 => by rw [written]; exact Function.update_self ..
      | x + 3 => zeros (x + 3) hx (by omega) (by omega)
    mem := fun a ha => keep₂.read (by cells) (keep₁.read (by cells) (hm a ha)) }

theorem steps_start (P : Program) (p0 : ℕ) (dec : Bool) (hneg : InRange W (-1)) (m : ℤ → BitVec W) :
    Steps (compileProgram P p0 dec) (dispPos P dec + frameSize P + 9) ⟨0, m⟩
      ⟨mainPos, startMem (frameSize P) (dispPos P dec) m⟩ := by
  have head := codeAt_headCode P p0 dec; have start := codeAt_startCode P p0 dec
  have neg₀ : effects headStraight m cNEG = wd W (-1) := by rw [effects_headStraight]; cell_read
  obtain ⟨-, -, neg⟩ := poolMem_consts (dispPos P dec) m
  have neg₁ : startMem (frameSize P) (dispPos P dec) m cNEG = wd W (-1) := by
    rw [show startMem (frameSize P) (dispPos P dec) m = effects (frameCode (frameSize P)) (poolMem (dispPos P dec) m)
      from effects_append _ _ _, (agreeOutside_frameCode (three_le_frameSize P) _).cell (by cells), neg]
  refine ((((steps_straight _ 0 m head.left (by simp [headStraight, Straight])).trans
    (steps_jump head.right neg₀ hneg)).trans
    (steps_straight _ _ _ start.left (by simp [startStraight, poolCode, frameCode, zeroCode, Straight, or_imp, forall_and]))).trans
    (steps_jump start.right neg₁ hneg)).cast_count ?_
  simp +arith [startStraight, poolCode, frameCode, zeroCode, headStraight]

end Light.Compiler
