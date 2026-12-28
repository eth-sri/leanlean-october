module

public import OAI.NumberTheory.DirichletL.Moments.FirstRetainedBlock

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFirstRetainedAssembly

open ActualEisensteinCubic ConcretePrimeRowBridge HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstRetainedPhysical CenteredMomentFirstRetainedSector CenteredMomentFirstRetainedBlock CenteredMomentFirstSectorTransform CenteredMomentFirstSectors CenteredMomentFirstPhysicalSource CenteredMomentFirstPhysicalDyadicAssembly CenteredMomentSourceRow CenteredMomentHeckeExpansion CenteredMomentSectorLocalization CenteredMomentFirstScale CenteredMomentLogDyadic

local notation "O"=>ActualEisensteinCubic.O

section
variable (η : Character) (m A : O) (t : ℝ) (S : Finset (Ideal O)) (c : Ideal O→ℂ)

def infiniteSector
    (C D:Ideal O)(hC:Supported C)(hD:Supported D)(W)(K X Z ξ) :=
  ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
    retainedInfiniteBlock η m A t S c C D hC hD E W K
      (frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K X) Z ξ)

theorem retained_energy_blocks(W)(K X Z ξ):
    CenteredMomentFirstSectorLocalization.retainedEnergy η m A t S c W K X Z ξ=
      ∑p:commonLabels (supportedColumns S) (supportedColumns S),
        rowWeight η m A 1 t p.val.1*star (rowWeight η m A 1 t p.val.2)*
          infiniteSector η m A t S c p.val.1 p.val.2
            (commonLabels_supported S p).1 (commonLabels_supported S p).2 W K X Z ξ :=by
  rw [retainedEnergy_common_sectors, ←Finset.sum_coe_sort _ (fun p:Ideal O×Ideal O=>
    ∑q∈pairSector p.1 p.2 (supportedColumns S) (supportedColumns S),
      c q.1*rowWeight η m A 1 t q.1 *star (c q.2*rowWeight η m A 1 t q.2) *
        retainedKernel q.1 q.2 W K X Z ξ)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [original_sector_fixed η m A t S c p.val.1 p.val.2
    (commonLabels_supported S p).1 (commonLabels_supported S p).2
    (commonLabels_data _ _ p.val.1 p.val.2 p.property).2.2 W K X Z ξ]
  exact congrArg (fun z=>rowWeight η m A 1 t p.val.1*star (rowWeight η m A 1 t p.val.2)*z)
    (by
        unfold fixedRetainedSector
        apply Finset.sum_congr rfl
        intro E hE
        unfold OAI.SevenEighths.CenteredMomentFirstCommonFourierTransport.fixedRetainedTerm
        generalize_proofs
        simp_rw [retainedFourierTerm_finite]
        rw [finite_pair_row_sum, retainedInfiniteBlock_eq_finite]
        unfold retainedBlock inactiveWeight
        dsimp only
        simp only [normValue_eq_embedding]
        congr 1
        apply Finset.sum_congr rfl
        intro h hh
        apply Finset.sum_congr rfl
        grind)

end

def physicalSector {ι }[Fintype ι][DecidableEq ι]
    (s:CenteredMomentCommonRadialData.Input ι)(Rbad seed)
    (m A)(t)(S)(C D:Ideal O)(hC:Supported C)(hD:Supported D)
    (W)(K X Z ξ) :=
  ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets C D,
    let R:=frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K X) Z ξ
    ∑n:Blocks (effectiveScale C D E K) R
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/ C.absNorm)
        (CenteredMomentOriginalCommonHarmonic.sourceRadius s/ D.absNorm),
      block s.η m A t S (CenteredMomentOriginalCommonHarmonic.coefficient s Rbad seed)
        C D hC hD E (CenteredMomentSecondRetainedRows.retainedRows R 1) W
        (fun _=>logAnnulus) K (dyadicScale (n 0)) (dyadicScale (n 1))
        (dyadicScale (n 2)) (dyadicScale (n 3))
