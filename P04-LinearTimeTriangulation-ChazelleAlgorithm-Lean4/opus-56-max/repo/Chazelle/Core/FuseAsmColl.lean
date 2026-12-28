module

public import Chazelle.Core.FuseAsmList

/-!
# WP-F fusion assembly, part 4: collecting the answers of the sweep

`clLoop` scans a result list (four words per result: flag, `h`, `lp`, `rp`) and appends the
triple of every result with flag `1` at the allocator (`collect`).  Registers (band `bFuse`):

| register | content |
|---|---|
| `70111` | number of results |
| `70112` | loop index |
| `70113` | cursor in the result list |
| `70114`, `70119` | scratch |
| `70105`, `70108`, `70117`, `70118` | constants `1`, `0`, `4`, `2` |
-/

namespace Chazelle.Core.FuseAsm

open Machine Programs

@[expose] public section

theorem chordListAt_append {m : ℕ → ℕ} {A : ℕ} {L : List (ℕ × ℕ × ℕ)} (h : ChordListAt m A L)
    {x : ℕ × ℕ × ℕ} (h0 : m (A + 3 * L.length) = x.1) (h1 : m (A + 3 * L.length + 1) = x.2.1)
    (h2 : m (A + 3 * L.length + 2) = x.2.2) : ChordListAt m A (L ++ [x]) := by
  grind [ChordListAt]

/-- The invariant of the collection loop. -/
structure CLI (W : ℕ) (R : List (ℕ × ℕ × ℕ × ℕ)) (RB LB : ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  i_le : c.nreg 70112 ≤ R.length
  cur : c.nreg 70113 = RB + 4 * c.nreg 70112
  alloc : c.nreg ALLOC = LB + 3 * (collect (R.take (c.nreg 70112))).length
  regs : ∀ r, r ≠ 70112 → r ≠ 70113 → r ≠ 70114 → r ≠ 70119 → r ≠ ALLOC → c.nreg r = c₀.nreg r
  low : ∀ a, a < LB → c.nmem a = c₀.nmem a
  list : ChordListAt c.nmem LB (collect (R.take (c.nreg 70112)))
  rr : c.rreg = c₀.rreg
  rm : c.rmem = c₀.rmem
  out : c.output = c₀.output
