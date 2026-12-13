module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.Tile
public import ImprovedExponents.PrunedProgram.Tiles.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

theorem tileP_spec {lim : Limits} {P : Program} (hP : P[Proc.tile]? = some tileBody)
    (hNew : NewRootSpec lim P) (hFill : FillListSpecP lim P) : TileSpecP lim P := by
  intro x μ C d hd
  refine ⟨tileBody, hP, ?_⟩
  have hlayout := C.ctx.layout; light_facts C C.ctx C.ctx.std
  have hcells : x.cells = x.s.roots.length + 1 := rfl; have hroom := C.room; have hroots := C.rootsPlace
  let Inv : ℕ → State → Prop := fun e σ =>
    ∃ (void : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [x.aA, x.aB, (x.aR + x.s.roots.length : ℕ), x.tr, x.fp, x.cur, x.box, x.L,
        (x.m - x.t : ℕ), e, x.s.cells.length, void], μ'⟩ ∧
      TrieMem μ' x.tr x.cap x.fp (Tile.trieAt x e) ∧
      SegN μ' x.aR (x.s.roots ++ [x.s.cells.length]) ∧
      SegOn x.m μ' x.aA x.encA ∧ SegOn x.m μ' x.aB x.encB ∧ SameOn x.Kept μ μ'
  unfold tTile
  light_call (hNew x.tr x.cap x.fp x.s.cells μ C.trie (by omega) (by omega) (by omega) _
    (by omega)) with _ μ₁ ⟨rfl, htrie, same⟩
  light_store (x.aR + x.s.roots.length) x.s.cells.length
  refine (Ends.while Inv (x.m - x.t + 1)
    (fun e => tFillList x.L (starBoxes x.L x.m x.t e).length + 30) ?start ?round ?done).mono ?time
    fun _ h => h
  case start =>
    exact ⟨0, _, congrArg (State.mk · _) (frame_append_zeros _ 1).symm, htrie.keep,
      SegN.snoc C.roots.keep _, C.segA.keep, C.segB.keep, by light_keep⟩
  case round =>
    rintro e _ he ⟨void, μ₁, rfl, htr, hrt, hA, hB, hsame⟩
    refine ⟨by light_side, by simp; omega, ?_⟩
    have hroot := x.s.root_new
    have hfill := hFill (Tile.fillArgs x e) μ₁ {
      ctx := C.ctx, stars_le := (by dsimp [Tile.fillArgs]; omega),
      root_ne := hroot.trans_ne C.rep.length_pos.ne'
      rep := fillUpTo_rep (arrT x.encA) (arrT x.encB) x.m x.t x.s C.rep e
      trie := htr, segA := hA, segB := hB
      room := (Tile.room (arrT x.encA) (arrT x.encB) x.L x.m x.t x.s.cells.length x.s.cells
        (by omega)).trans C.room }
    simp only [Tile.fillArgs, FillListArgs.vals, FillListArgs.root, FillListArgs.boxes, hroot] at hfill
    light_call (hfill _ (by omega)) with void' μ₂ ⟨htrie', same'⟩
    light_set (e + 1 : ℕ)
    exact ⟨void', μ₂, rfl, htrie', hrt.keep, hA.keep, hB.keep, by light_keep⟩
  case done => rintro _ ⟨_, _, rfl, htr, hrt, -, -, hsame⟩; exact ⟨by light_side, by simp, htr, hrt, hsame⟩
  case time =>
    have hsum := Tile.time_le x.L x.m x.t (x.m - x.t + 1)
    have htest : ∀ y : ℕ, 1 + (1 + 1 + 1) + 1 + 1 + y = 6 + y := fun y => by omega
    simp only [Cond.cost, Expr.cost, htest]; light_time

end Light.Sec4
