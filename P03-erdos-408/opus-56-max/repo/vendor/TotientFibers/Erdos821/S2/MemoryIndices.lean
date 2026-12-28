module

public import Erdos821.S2.HistorySizes

/-! Index multiplicities and zero counts used for local damping cancellation. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

section
variable {g : P.Group}

section
variable (z : P.Memory g)

theorem memoryEntry_enumeration :
    (Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) = z := by
  let v : List.Vector (P.Particle g) z.card := ⟨z.toList, Multiset.length_toList z⟩
  rw [Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map, show List.ofFn (memoryEntry z) = z.toList by
      rw [show memoryEntry z = v.get by
          funext i
          rfl, ← List.Vector.toList_ofFn, List.Vector.ofFn_get]
      rfl, Multiset.coe_toList]

theorem deleteMemoryIndices_eq_map
    (B) :
    deleteMemoryIndices z B = (Finset.univ \ B).val.map (memoryEntry z) := by
  simp only [deleteMemoryIndices, ← Multiset.map_coe, Finset.coe_toList]

theorem zeroMemoryIndices_card :
    (zeroMemoryIndices z).card = (z.filter (fun u => u.2 = 0)).card := by
  calc
    _ = ((Finset.univ.val.map (memoryEntry z)).filter
        (fun u => u.2 = 0)).card := by
      simp only [Multiset.filter_map, Multiset.card_map]
      rfl
    _ = _ := by rw [memoryEntry_enumeration]

theorem zeroMemoryIndices_delete_card
    (B) (hB : B ⊆ zeroMemoryIndices z) :
    (zeroMemoryIndices (deleteMemoryIndices z B)).card =
      (zeroMemoryIndices z).card - B.card := by
  rw [zeroMemoryIndices_card, deleteMemoryIndices_eq_map,
    Multiset.filter_map, Multiset.card_map]
  have he : (Finset.univ \ B).filter (fun i => (memoryEntry z i).2 = 0) =
      zeroMemoryIndices z \ B := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, zeroMemoryIndices]
    tauto
  change ((Finset.univ \ B).filter (fun i => (memoryEntry z i).2 = 0)).card = _
  grind

theorem zeroMemoryIndices_add_card (w) :
    (zeroMemoryIndices (z + w)).card = (zeroMemoryIndices z).card + (zeroMemoryIndices w).card := by
  simp only [zeroMemoryIndices_card, Multiset.filter_add, Multiset.card_add]

end

theorem zeroMemoryIndices_birth_card {b : ℕ} (p : Fin b → P.Prime g) :
    (zeroMemoryIndices (zeroBirthBatch p)).card = b := by
  rw [zeroMemoryIndices_card, show (zeroBirthBatch p).filter (fun u => u.2 = 0) = zeroBirthBatch p by
      apply Multiset.filter_eq_self.mpr
      intro u hu
      unfold zeroBirthBatch at hu
      simp only [Multiset.mem_coe, List.mem_ofFn] at hu
      grind, zeroBirthBatch_card]

end

/-- Local rho factors cancel exactly, including old zero multiplicities. -/
theorem local_rho_cancellation (rho q eta V : ℝ) (hρ : rho ≠ 0)
    (Z t b) (ht : t ≤ Z) :
    rho ^ Z * (-eta / rho) ^ t * (q / rho ^ (2 : ℕ)) ^ (Z - t) *
      (-eta * V / rho) ^ b * rho ^ (Z - t + b) =
      (-eta) ^ t * q ^ (Z - t) * (-eta * V) ^ b := by
  have hZ : Z = Z - t + t := by omega
  rw [show rho ^ Z = rho ^ (Z - t) * rho ^ t by grind]
  simp only [div_pow, pow_add]
  field_simp [hρ]
  ring
