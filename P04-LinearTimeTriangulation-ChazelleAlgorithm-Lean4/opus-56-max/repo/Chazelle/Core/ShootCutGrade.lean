module

public import Chazelle.Auto
public import Chazelle.Core.SpecPhases

/-!
# WP-G, part 11: reading the grade table

The grade table (`GradeRaw`) holds robustly below the entry allocator `A` of the oracles.  Every
word the oracles read from it (the handle words, the powers of two, the halving table, the
entries and their descriptor and normal-form handles) then lies below `A` (`grade_addrs`): a
word at or above `A` could be replaced by a padding value (`pad`) that contradicts a value the
table pins down.  So these words keep their values while the oracles write above `A`.
-/

namespace Chazelle.Core

@[expose] public section

namespace ShootCut

variable {Z a g i : ℕ}

/-- The memory `m` below `A`, the value `Z` from `A` on. -/
def pad (m : ℕ → ℕ) (A Z : ℕ) : ℕ → ℕ := fun a => if a < A then m a else Z

theorem pad_lt {m : ℕ → ℕ} {A : ℕ} (h : a < A) : pad m A Z a = m a := ite_eq_left h

theorem pad_ge {m : ℕ → ℕ} {A : ℕ} (h : A ≤ a) : pad m A Z a = Z := auto ite_eq_right

theorem robust_pad {A : ℕ} {m : ℕ → ℕ} {Φ : (ℕ → ℕ) → Prop} (h : Robust A m Φ) (Z : ℕ) :
    Φ (pad m A Z) := h _ fun _ ha => pad_lt ha

variable {O : OracleIface} {P : Polygon} {m : ℕ → ℕ} {h A : ℕ}

/-- The address of the entry `(g, i)`. -/
def entryAddr (m : ℕ → ℕ) (h g i : ℕ) : ℕ := m (m (h + 2) + g) + 3 * i

/-- **The grade table lies below its bound** (handle words, powers of two, halving table). -/
theorem grade_low (hR : Robust A m fun m' => GradeRaw O P m' h A) :
    h + 3 < A ∧ (∀ j, j ≤ topGrade P.n + 1 → m (h + 1) + 2 + j < A) ∧
      (∀ x, x ≤ P.n → m (h + 3) + x < A) := by
  -- the handle `h` itself
  have h3 : h + 3 < A := by
    by_contra hA
    have := (robust_pad hR (A + 1)).2.2.1 0 (Nat.zero_le _)
    grind [pad_ge]
  refine ⟨h3, fun j hj => ?_, fun x hx => ?_⟩
  · by_contra hA
    have := ((robust_pad hR (2 ^ j + 1)).2.1.2.2.1 j hj).1
    grind [pad]
  · by_contra hA
    have := (robust_pad hR (x / 2 + 1)).2.2.1 x hx
    grind [pad]

/-- **The grade context carries a halving table** (finding R-D3). -/
theorem gradeCtx_halves (O : OracleIface) : O.gradeCtx.Halves := by
  intro P m g A hh
  obtain ⟨h1, -, h3⟩ := grade_low hh
  exact ⟨h1, fun x hx => ⟨h3 x hx, hh.holds.2.2.1 x hx⟩⟩

set_option hygiene false

local macro "by_contra_hA" : tactic => `(tactic| (
    by_contra hA
    set Z := A + P.n + 1
    obtain ⟨H, C, N, hC, -, -, -, -, -, hm, -⟩ := (robust_pad hR Z).2.2.2 g i
      (by grind [pad_lt]) hi))

/-- **The entries lie below the bound**: the row word, the entry and its three words. -/
theorem grade_entry (hR : Robust A m fun m' => GradeRaw O P m' h A) (hg : g < m h)
    (hi : i < gradeCount P.n g) :
    h + 2 < A ∧ m (h + 2) + g < A ∧ entryAddr m h g i + 2 < A := by
  have hh : h < A := by
    by_contra hA
    have := (robust_pad hR (topGrade P.n + 2)).1
    grind [pad_ge]
  -- a descriptor whose words are all the padding value `Z > n` is impossible
  have h2 : h + 2 < A := by
    by_contra_hA
    grind [pad, ChainDescAt]
  have hr : m (h + 2) + g < A := by
    by_contra_hA
    grind [pad, ChainDescAt]
  have hE : entryAddr m h g i < A := by
    by_contra_hA
    grind [pad, entryAddr, ChainDescAt]
  -- the descriptor word is below the bound (`ChainWF`)
  have hE2 : entryAddr m h g i + 2 < A := by
    by_contra hA
    set Z := A + m (entryAddr m h g i) + 1
    obtain ⟨H, C, N, -, -, -, -, -, -, -, -, -, -, e1, -⟩ := (robust_pad hR Z).2.2.2 g i
      (by grind [pad_lt]) hi
    grind [pad, entryAddr]
  omega
