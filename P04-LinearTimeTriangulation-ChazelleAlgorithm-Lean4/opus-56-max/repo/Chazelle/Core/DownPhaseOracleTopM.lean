module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleRamB
public import Chazelle.Core.ShootCutWalk
public import Chazelle.Core.ShootCutGrade

/-!
# WP-M (E7-B, part 7): the top of a chain from the grade table (mathematics of O5)

The top of the chain `C_A` of a subarc is read from the grade table, without scanning the chain:
the aligned blocks of a dyadic cover of its edges are grade chains, whose descriptors hold their
tops (`block_top`: the top of the block `(g, b)` is at least as high as every vertex of the
block).  The running maximum over the covered vertices then is the top (`topIdx_of_max`: the
topmost vertex of a chain of `Q` is unique, by distinct heights).
-/

namespace Chazelle.Core.IOrc

@[expose] public section

variable {h A g b j : ℕ}

variable {O : OracleIface} {P : Polygon}

/-- The descriptor handle of the grade chain `(g, b)` in the memory `m`. -/
def blkD (m : ℕ → ℕ) (h g b : ℕ) : ℕ := m (m (m (h + 2) + g) + 3 * b)

/-- **The top of a block of the grade table.**  For a full block `(g, b)` (`g ≥ 1` processed,
`(b + 1) 2^g ≤ n - 1`), the words read lie below the bound of the table, the top index `T` read
from the descriptor is at most `2^g`, and the vertex `b 2^g + T` of `Q` is at least as high as
every vertex of the block. -/
theorem block_top {m : ℕ → ℕ} (hR : Robust A m fun m' => GradeRaw O P m' h A)
    (hg : g < m h) (hb : (b + 1) * 2 ^ g ≤ P.n - 1) :
    h + 2 < A ∧ m (h + 2) + g < A ∧ m (m (h + 2) + g) + 3 * b < A ∧ blkD m h g b + 3 < A ∧
      m (blkD m h g b + 3) ≤ 2 ^ g ∧
      ∀ k, k ≤ 2 ^ g → (P.sheared.vtx (b * 2 ^ g + k)).2 ≤
        (P.sheared.vtx (b * 2 ^ g + m (blkD m h g b + 3))).2 := by
  have hbc : b < gradeCount P.n g := by
    unfold gradeCount
    have : b * 2 ^ g ≤ P.n - 2 := by
      grind
    have := Nat.div_le_div_right (c := 2 ^ g) this
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos g)] at this
    omega
  obtain ⟨h2, hr, hE⟩ := auto ShootCut.grade_entry
  obtain ⟨H, C, N, hC, hwf, hP, -, -, hs, hmm, -⟩ := hR.holds.2.2.2 g b hg hbc
  have hD5 : blkD m h g b + 5 ≤ A := hwf.1
  have_hQ_3
  have hsC : C.s = b * 2 ^ g := hs
  have hT : m (blkD m h g b + 3) = C.topIdx := hC.2.2.2.2.1
  have hx : C.s + C.m < P.sheared.n := by
    grind
  refine ⟨h2, hr, by unfold ShootCut.entryAddr at hE; omega, by omega, ?_, fun k hk => ?_⟩
  · grind [Chain.topIdx]
  · have hk' : k ≤ C.m := by grind
    have h1 := C.vertex_snd_le_top hk'
    rw [auto ShootCut.grade_vertex, hsC] at h1
    rw [hT]
    have := ShootCut.grade_vertex hP hx C.topIdx_le
    rw [hsC] at this
    rwa [← this]

/-- **The top of a chain is its unique highest vertex** (distinct heights): a chain vertex at
least as high as all chain vertices is the top. -/
theorem topIdx_of_max {C : Chain} (hD : C.P.DistinctHeights) (hj : j ≤ C.m)
    (hmax : ∀ k, k ≤ C.m → (C.vertex k).2 ≤ (C.vertex j).2) : C.topIdx = j := by
  by_contra hne
  refine hD _ _ (C.edgeIdx_lt j) (C.edgeIdx_lt C.topIdx) ?_ (le_antisymm (C.vertex_snd_le_top hj) (hmax C.topIdx C.topIdx_le))
  intro he
  have := C.sideEdgeIdx_inj hj C.topIdx_le he
  omega
