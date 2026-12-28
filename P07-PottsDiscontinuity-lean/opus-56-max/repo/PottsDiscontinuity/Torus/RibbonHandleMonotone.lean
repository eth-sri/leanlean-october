module

public import PottsDiscontinuity.Torus.RibbonEuler

/-!
# Monotonicity of the attachment handle count

Extend any order of the old open edges by the newly open edges. Handle events
cannot be lost. Order independence transfers this to the coordinate-defined count.
-/

@[expose] public section

namespace PottsDiscontinuity.Torus

variable {N M : ℕ}

@[simp] theorem mem_openEdgeList_iff (A : RCConfig N M) (v : Fin N × Fin M) :
    v ∈ openEdgeList A ↔ A v = true := by
  simp only [openEdgeList, List.mem_filter, mem_diamondEdgeOrder, true_and]

theorem attachmentHandleCount_le_cons (hN : Even N) (hM : Even M)
    (v : Fin N × Fin M) (L : List (Fin N × Fin M)) :
    attachmentHandleCount hN hM L ≤ attachmentHandleCount hN hM (v :: L) := by
  grind [attachmentHandleCount_cons]

theorem attachmentHandleCount_le_append (hN : Even N) (hM : Even M)
    (L K : List (Fin N × Fin M)) :
    attachmentHandleCount hN hM K ≤ attachmentHandleCount hN hM (L ++ K) := by
  induction L with
  | nil => exact le_rfl
  | cons v L ih => grind [attachmentHandleCount_le_cons]

theorem attachmentHandleCount_eq_ribbonHandleCount (hN : Even N) (hM : Even M)
    (L : List (Fin N × Fin M)) (hL : L.Nodup) :
    attachmentHandleCount hN hM L = ribbonHandleCount hN hM (configOfList L) := by
  apply attachmentHandleCount_order_independent hN hM L _ hL (openEdgeList_nodup _)
  simp

/-- Opening additional indexed edges cannot decrease the number of handles. -/
theorem ribbonHandleCount_mono (hN : Even N) (hM : Even M) (A B : RCConfig N M)
    (hAB : ∀ v, A v = true → B v = true) :
    ribbonHandleCount hN hM A ≤ ribbonHandleCount hN hM B := by
  let E : RCConfig N M := fun v => B v && !A v
  let L := openEdgeList E
  let K := openEdgeList A
  have hcfg : configOfList (L ++ K) = B := by
    funext v
    change decide (v ∈ openEdgeList E ++ openEdgeList A) = B v
    simp 
    grind [Bool.not] 
  have hm := attachmentHandleCount_le_append hN hM L K
  rwa [attachmentHandleCount_eq_ribbonHandleCount hN hM _ ((openEdgeList_nodup E).append (openEdgeList_nodup A) (by
      apply List.disjoint_left.mpr
      grind [mem_openEdgeList_iff])), hcfg] at hm

end PottsDiscontinuity.Torus
