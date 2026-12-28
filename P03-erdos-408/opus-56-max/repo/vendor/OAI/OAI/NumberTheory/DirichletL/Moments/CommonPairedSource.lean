module

public import OAI.NumberTheory.DirichletL.Moments.CommonLinearNormalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonPairedSource

open CanonicalQuadraticSieve CenteredMomentCommonLinearSource CenteredMomentCommonLinearNormalization CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentExceptionalMaskedSource CenteredMomentExceptionalAmplitudePair

local notation "O" => HeckeFamily.O

variable {ι :Type*} [Fintype ι] [DecidableEq ι]

variable (s : Input ι) (C : Ideal O) (hC : Supported C) (R seed L : Ideal O)

def normalizedColumn(z) :=
  (Real.sqrt (volume s.toData):ℂ)⁻¹*sourceColumn s C hC R seed L z

theorem norm_column
    (hseed:seed∣C)(z):
    ‖normalizedColumn s C hC R seed L z‖≤
      ∑B:actualAllocations s.pools C,‖commonScalar s C R B‖*
        ‖maskedAmplitude (commonData s C R B) L z‖ :=by
  unfold normalizedColumn
  rw [source_normalized s C hC R seed L hseed]
  simpa  using norm_sum_le
    Finset.univ
    (fun B=>commonScalar s C R B*maskedAmplitude (commonData s C R B) L z)
