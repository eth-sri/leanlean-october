module

public import OAI.NumberTheory.DirichletL.PrimeRows.NormFiberExtraction
public import OAI.NumberTheory.DirichletL.Mellin.FiniteEulerRestoration

public section

namespace OAI

open Finset Complex

open scoped Classical

namespace CompactScaleBridge

open ConcretePrimeRowBridge

theorem idealsUpTo_card_le (N) :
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
    exact (mem_idealsUpTo.mp hI).2
  have hcast : (ShortDraftLatticeCount.q
      (ActualEisensteinCoordinates.coords (idealGenerator I))).toNat =
      ShortDraftLatticeCount.q
        (ActualEisensteinCoordinates.coords (idealGenerator I)) :=
    Int.toNat_of_nonneg (ShortDraftLatticeCount.qO_nonneg (idealGenerator I))
  change (ShortDraftLatticeCount.q
    (ActualEisensteinCoordinates.coords (idealGenerator I))).toNat ≤ N at hqNat
  omega
