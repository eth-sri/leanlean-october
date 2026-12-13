module

public import ThreeSumApsp.Lang.Lib.Seg
public import ThreeSumApsp.Lang.Rules

@[expose] public section

namespace Light

open ThreeSumApsp

variable {μ μ' : ℕ → ℤ} {a N top top' i k n : ℕ} {l : List ℤ} {U U' : ℤ}

structure ListAt (μ : ℕ → ℤ) (a : ℕ) (l : List ℤ) (N top : ℕ) : Prop where
  len : l.length = N
  seg : Seg μ a l
  below : a + N ≤ top := by light_arith

structure ArrayAt (μ : ℕ → ℤ) (a : ℕ) (l : List ℤ) (N : ℕ) (U : ℤ) (top : ℕ) : Prop where
  len : l.length = N
  seg : Seg μ a l
  bound : AbsLe l U
  below : a + N ≤ top := by light_arith

namespace ListAt

theorem keep (h : ListAt μ a l N top)
    (hs : SameOn (fun b => Inside a N b ∧ b < top) μ μ' := by light_keep) : ListAt μ' a l N top :=
  { h with seg := h.seg.congr fun i hi => hs _ (by have := h.len; have := h.below; omega) }

theorem mono (h : ListAt μ a l N top) (ht : top ≤ top' := by light_arith) : ListAt μ a l N top' :=
  { h with below := h.below.trans ht }

theorem read (h : ListAt μ a l N top) (hi : i < N) : μ (a + i) = l.getD i 0 := h.seg.getD (h.len ▸ hi) 0

theorem drop_take (h : ListAt μ a l N top) (hk : k + n ≤ N) :
    ListAt μ (a + k) ((l.drop k).take n) n top :=
  ⟨by rw [List.length_take, List.length_drop, h.len]; omega, (h.seg.drop k).take n, by have := h.below; omega⟩

end ListAt

namespace ArrayAt

theorem listAt (h : ArrayAt μ a l N U top) : ListAt μ a l N top := { h with }

theorem keep (h : ArrayAt μ a l N U top)
    (hs : SameOn (fun b => Inside a N b ∧ b < top) μ μ' := by light_keep) : ArrayAt μ' a l N U top :=
  { h with seg := (h.listAt.keep hs).seg }

theorem mono (h : ArrayAt μ a l N U top) (hU : U ≤ U' := by light_arith)
    (ht : top ≤ top' := by light_arith) : ArrayAt μ a l N U' top' :=
  { h with bound := fun x hx => (h.bound x hx).trans hU, below := h.below.trans ht }

theorem read (h : ArrayAt μ a l N U top) (hi : i < N) : μ (a + i) = l.getD i 0 := h.listAt.read hi

theorem abs_read_le (h : ArrayAt μ a l N U top) (hi : i < N) : |μ (a + i)| ≤ U := by
  rw [h.seg i (h.len ▸ hi)]; exact h.bound.getElem _

theorem drop_take (h : ArrayAt μ a l N U top) (hk : k + n ≤ N) :
    ArrayAt μ (a + k) ((l.drop k).take n) n U top :=
  { h.listAt.drop_take hk with bound := fun x hx => h.bound x (List.mem_of_mem_drop (List.mem_of_mem_take hx)) }

end ArrayAt

structure IndexAt (μ : ℕ → ℤ) (a : ℕ) (l : List ℕ) (N p top : ℕ) : Prop where
  len : l.length = N
  seg : SegN μ a l
  lt : ∀ x ∈ l, x < p
  below : a + N ≤ top := by light_arith

namespace IndexAt

variable {l : List ℕ} {p : ℕ}

theorem keep (h : IndexAt μ a l N p top)
    (hs : SameOn (fun b => Inside a N b ∧ b < top) μ μ' := by light_keep) : IndexAt μ' a l N p top :=
  { h with seg := Seg.congr h.seg fun i hi => hs _ (by have := h.len; have := h.below; rw [List.length_map] at hi; omega) }

theorem read (h : IndexAt μ a l N p top) (hi : i < N) : μ (a + i) = (l.getD i 0 : ℕ) := h.seg.read (h.len ▸ hi)

theorem getD_lt (h : IndexAt μ a l N p top) (hi : i < N) : l.getD i 0 < p := by
  have hl : i < l.length := h.len ▸ hi; rw [List.getD_eq_getElem _ 0 hl]; exact h.lt _ (List.getElem_mem hl)

end IndexAt

end Light
