module
public import ImprovedExponents.Batch.Space

@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch.Grid
open ThreeSumApsp Light

variable {a : Grid} {fr : ℕ} {lim : Limits}

def Ready (a : Grid) (fr : ℕ) (μ : Memory) (j r : ℕ) :=
  (a.panel (a.ptr fr j r)).Done (a.left j r) (a.right j) μ

namespace Safe

def Board (_ : a.Safe fr lim) (μ : Memory) (k : ℕ) := ∀ j r, j < a.z.H a.x.n → r < a.z.S →
    j * a.z.S + r < k → a.Ready fr μ j r

variable {C : a.Safe fr lim} {μ ν : Memory} {i j k r : ℕ}

theorem Board.start : C.Board μ 0 := by intro j r _ _ h;omega

theorem Board.next (h : C.Board μ (j*a.z.S+r)) (hr : r < a.z.S) (b : a.Ready fr μ j r) :
    C.Board μ (j*a.z.S+r+1) := by
  intro j' r' hj hr' lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt|eq
  · exact h _ _ hj hr' lt
  obtain ⟨rfl,rfl⟩ := Nat.mul_add_inj_of_lt hr' hr eq
  exact b

theorem Board.keep (h : C.Board μ k)
    (he : ∀ u, a.base fr ≤ u → u < a.slot fr k → ν u = μ u) : C.Board ν k := by
  intro j r hj hr lt
  have hk := C.limit (Nat.mul_add_lt_mul hj hr)
  have hl := C.length (a.ptr fr j r)
  refine (C.ok hk.2).keepDone (h _ _ hj hr lt) (fun i hi hs => he i (hk.1.trans hi) ?_)
  refine hs.trans_le (hl.trans ?_)
  have := Nat.mul_add_le_mul lt (le_refl (stride a.x.n))
  unfold ptr slot;omega

theorem count_le (C : a.Safe fr lim) : a.z.H a.x.n*a.z.S ≤ lim.space := by
  have := C.tail
  have he := C.slots.trans (Nat.le_mul_of_pos_right _ (stride_pos a.x.n))
  unfold work slot at *;omega
end Safe
end ImprovedExponents.Batch.Grid
