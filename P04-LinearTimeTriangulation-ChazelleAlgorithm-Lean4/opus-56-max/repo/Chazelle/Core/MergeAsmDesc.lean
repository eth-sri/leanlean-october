module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.MergeAsmLoop
public import Chazelle.Core.NFLocateHost

/-!
# WP-F merge assembly, part 5: the copied model descriptor

A chain descriptor whose host layout lies below `E` survives any change of the memory at or
above `E`, and can be copied (five words) to another place: `hostAt_agree`,
`chainDescAt_copy`, `chainWF_copy`.  The model descriptor built by `descS` (`0`, then the copy)
describes the chain model and is well formed (`modelDesc_copy`).
-/

namespace Chazelle.Core.MergeAsm

@[expose] public section

variable {m m' : ℕ → ℕ} {h E bw d E' A : ℕ} {H : Host} {Q P : Polygon} {C : Chain}

/-- A host layout below `E` survives a change of the memory at or above `E`. -/
theorem hostAt_agree (hH : HostAt m h H)
    (hE : h + 3 * H.length + 4 ≤ E) (he : sameBelow E m' m) : HostAt m' h H := by
  grind [HostAt]

/-- **Copying a chain descriptor** (host layout below `E`, the five words copied to `d`). -/
theorem chainDescAt_copy
    (hC : ChainDescAt m bw Q H C) (hE : m bw + 3 * H.length + 4 ≤ E)
    (he : sameBelow E m' m) (hc : ∀ j, j < 5 → m' (d + j) = m (bw + j)) :
    ChainDescAt m' d Q H C := by
  obtain_h0
  grind [hostAt_agree]

section
variable (hwf : ChainWF P E m bw) (hC : ChainDescAt m bw P.sheared H C)
include hwf hC

/-- **A well-formed copy of a chain descriptor.** -/
theorem chainWF_copy
    (he : sameBelow E m' m) (hc : ∀ j, j < 5 → m' (d + j) = m (bw + j))
    (hd : d + 5 ≤ E') (hEE : E ≤ E') : ChainWF P E' m' d := by
  obtain_hl
  subst_hHH
  grind

/-- **The copied model descriptor**: `m' A = 0` and the five words of the chain descriptor at
`bw` copied to `A + 1` describe the chain model and are well formed below any `E' ≥ A + 6`. -/
theorem modelDesc_copy
    (hEA : E ≤ A)
    (he : sameBelow E m' m) (h0 : m' A = 0)
    (hc : ∀ j, j < 5 → m' (A + 1 + j) = m (bw + j)) (hE' : A + 6 ≤ E') :
    ModelDescAt m' A P.sheared C.model ∧ ModelDescWF P E' m' A := by
  obtain_hEb
  refine ⟨Or.inl ⟨h0, H, C, auto chainDescAt_copy, rfl⟩, by omega, fun _ => ?_⟩
  grind [chainWF_copy]

end

/-- **The model descriptor survives** a change of the memory at or above `E` (for a descriptor
of a chain model built as above). -/
theorem modelDesc_agree
    (hwf : ModelDescWF P E m A) (h0 : m A = 0) (hC : ChainDescAt m (A + 1) P.sheared H C)
    (he : sameBelow E m' m) :
    ModelDescAt m' A P.sheared C.model ∧ ModelDescWF P E m' A ∧
      ChainDescAt m' (A + 1) P.sheared H C ∧ m' A = 0 := by
  grind [ModelDescAt, chainWF_copy, ModelDescWF, ChainWF, chainDescAt_copy]

/-- The number of edges of a chain with a well-formed descriptor: `2 m + 2 ≤ 128 n`. -/
theorem chain_m_le
    (hwf : ChainWF P E m bw) (hC : ChainDescAt m bw P.sheared H C) : 2 * C.m + 2 ≤ 128 * P.n := by
  obtain ⟨hl, hHW, -⟩ := hwf.2 H C hC
  have h1 := C.add_one_le
  have h2 : C.P.n = (H.pts P.n).length := by
    rw [hC.2.1, ← show P.sheared.n = P.n from shear_n _ _]; simp [Host.poly, Polygon.n]
  have h3 := Host.pts_length_le hHW
  have h4 : H.length * P.n ≤ 64 * P.n := Nat.mul_le_mul_right _ hl
  omega
