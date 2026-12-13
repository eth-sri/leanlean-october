module

public import OAI.NumberTheory.DirichletL.PrimeRows.NormFiberExtraction

@[expose] public noncomputable section

namespace OAI.CompactScaleBridge
open scoped Topology
open Finset
open scoped Classical LSeries.notation ArithmeticFunction.Moebius
open Ideal ConcretePrimeRowBridge ShortDraftHeckeBridge

theorem idealsUpTo_card_le (N : ℕ) :
    (idealsUpTo N).card ≤ 64 * (N + 1) := by
  classical
  rw [← show (columnsUpTo N).card = (idealsUpTo N).card by
    unfold columnsUpTo
    exact Finset.card_image_of_injective _ idealGenerator_injective]
  apply ShortDraftLatticeCount.actual_eisenstein_count
  intro x hx
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hx
  have hqNat : ShortDraftLatticeCount.qNat (idealGenerator I) ≤ N := by
    rw [ActualEisensteinCubic.qNat_eq_absNorm_span, span_idealGenerator]
    exact mem_idealsUpTo.mp hI |>.2
  have hnonneg := ShortDraftLatticeCount.qO_nonneg <| idealGenerator I
  have hqInt :
      (ShortDraftLatticeCount.q
        (ActualEisensteinCoordinates.coords <| idealGenerator I) |>.toNat : ℤ) ≤ N := by
    exact_mod_cast hqNat
  simpa only [Int.toNat_of_nonneg hnonneg] using hqInt

end OAI.CompactScaleBridge
