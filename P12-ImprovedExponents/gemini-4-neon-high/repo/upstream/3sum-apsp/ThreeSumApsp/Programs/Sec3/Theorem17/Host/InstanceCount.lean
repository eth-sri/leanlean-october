module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.InstanceData
public import ThreeSumApsp.Sec3.Theorem17.Instances
public import ThreeSumApsp.Spec.Sec3.Theorem17.Classes

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

theorem HostData.m_le {n D g p : ℕ} {AB BC AC : List ℤ} (h : BigCase n D g) (hp : p ∈ primesInRange D) :
    (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).m ≤ 4 * n * g := by
  obtain ⟨hD, hDn, hg, -⟩ := h
  have hD1 : 1 ≤ D := by omega
  have hcap : 1 ≤ queryCapNat n D := by rw [queryCapNat_eq n hD1]; exact one_le_queryCap hD1 hDn
  have hcard : (((triOf n AB BC AC).instanceIndices D g p).card : ℝ) ≤ ((4 * n * g : ℕ) : ℝ) := by
    push_cast; exact (triOf n AB BC AC).card_instanceIndices_le hD hDn hg hp
  rw [HostData.m, show (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).h = numPieces n D g from
      numPiecesNat_eq n D hg (pieceSize_pos hD hg),
    show (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).chunkCount = (triOf n AB BC AC).totalChunks D p from
      length_chunkTab_eq_totalChunks n AB BC AC (mem_primesInRange.mp hp).1.ne_zero hD1 hcap,
    Nat.mul_comm, ← TriangleInstance.card_instanceIndices]
  exact_mod_cast hcard

end Light.Sec3
