module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

def tileRound : Stmt :=
  .call Proc.fillList [v 9, v 10, v 0, v 1, v 3, v 4, v 5, v 6, v 7, v 8] 11 ;; .set 9 (v 9 +' k 1)

def tileBody : Stmt :=
  .call Proc.newRoot [v 3, v 4] 10 ;; .store (v 2) (v 10) ;; .while (v 9 ≤' v 8) tileRound

namespace Tile

theorem room (a b : List ℤ) (L m t root : ℕ) (T : List ℤ) {e : ℕ} (he : e ≤ m - t) :
    (fillUpTo a b L m t root e (trieNew T)).length + 11 * L * (starBoxes L m t e).length ≤
      T.length + 11 * (1 + L * (boxes L m t).card) := by
  have hused := length_fillUpTo_le_sum a b L m t root e (trieNew T); rw [length_trieNew] at hused
  have hlists := List.sum_map_range_mono (fun e => (starBoxes L m t e).length) (show e + 1 ≤ m - t + 1 by omega)
  rw [sum_length_starBoxes, List.range_succ, List.map_append, List.sum_append] at hlists
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hlists
  have hmul := Nat.mul_le_mul_left (11 * L) hlists; rw [Nat.mul_add] at hmul
  have : 11 * (1 + L * (boxes L m t).card) = 11 + 11 * L * (boxes L m t).card := by ring
  omega

theorem time_le (L m t n : ℕ) :
    ∑ i ∈ Finset.range n, (6 + (tFillList L (starBoxes L m t i).length + 30)) ≤
      ((List.range n).map fun e => tFillList L (starBoxes L m t e).length + 60).sum := by
  rw [List.sum_map_range]; exact Finset.sum_le_sum fun _ _ => by omega

def trieAt (x : TileArgs) (e : ℕ) : List ℤ :=
  fillUpTo (arrT x.encA) (arrT x.encB) x.L x.m x.t x.s.cells.length e (trieNew x.s.cells)

def fillArgs (x : TileArgs) (e : ℕ) : FillListArgs :=
  { x with e := e, tile := x.s.roots.length, roots := x.s.new.root, T := trieAt x e }

end Tile
end Light.Sec4
