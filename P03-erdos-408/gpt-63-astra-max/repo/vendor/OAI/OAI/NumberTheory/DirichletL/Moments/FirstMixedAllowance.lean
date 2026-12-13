module

public import OAI.NumberTheory.DirichletL.Moments.AllocatedChildCapacity
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplificationChoice

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstSecondCapacityLedger
open scoped Classical
open CenteredMomentAllocatedChildCapacity CenteredMomentDivisorRaw CenteredMomentDivisorAllocation
variable {ι:Type*}[Fintype ι][DecidableEq ι]

section
variable (D:EisIdeal) (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2)))

theorem formal_reduction_pays_slots (Z:ℝ)(hZ:1<Z)(P:ι→ℝ)(hP:∀i,1≤P i):
    (∑i,Real.logb Z (P i))-remainingLogs D a Z P≤
      Real.logb Z (formalReductionFactor D a P) := by
  have hp :=fun i=>zero_lt_one.trans_le <| hP i
  have hs:=congrArg (Real.logb Z) <| split_slot_product D a P
  rw [Real.logb_mul (Finset.prod_pos fun i _=>hp i).ne'
    (Finset.prod_pos fun i _=>hp i).ne',
    Real.logb_prod _ _ fun i _=>hp i |>.ne',
    Real.logb_prod _ _ fun i _=>hp i |>.ne',
    Real.logb_prod _ _ fun i _=>hp i |>.ne'] at hs
  rw [formalReductionFactor,Real.logb_mul (selectedNorm_pos D a).ne'
    (Finset.prod_pos fun i _=>hp i).ne',
    Real.logb_prod _ _ fun i _=>hp i |>.ne']
  have hn:=Real.logb_nonneg hZ <| selectedNorm_ge_one D a
  dsimp only [remainingLogs]
  linarith

theorem affine_reduction_le_parent (Z κ:ℝ)(hZ:1<Z)(hκ:0≤κ)(P:ι→ℝ)(hP:∀i,1≤P i):
    -Real.logb Z (formalReductionFactor D a P)+(6*κ-1)*remainingLogs D a Z P≤
      (6*κ-1)*(∑i,Real.logb Z (P i)) := by
  have hred:=formal_reduction_pays_slots D a Z hZ P hP
  have hrem:=remainingLogs_le D a Z hZ P hP
  nlinarith

end

lemma width_defect_cost (x B δ:ℝ)(hB:0≤B)(hδ:0≤δ)(hx:x≤δ):
    x+max (B-x) 0/6≤δ+B/6 := by
  grind

end OAI.SevenEighths.CenteredMomentFirstSecondCapacityLedger

namespace OAI.SevenEighths.CenteredMomentFirstSecondLossParameters

def depth (Mcap σ:ℝ):ℕ:=⌈2*Mcap/σ⌉₊+1

lemma depth_covers (Mcap σ:ℝ)(hσ:0<σ):Mcap<(depth Mcap σ:ℝ)*σ/2 := by
  have hn :=div_le_iff₀ hσ |>.mp <| Nat.le_ceil <| 2*Mcap/σ
  simp only [depth,Nat.cast_add,Nat.cast_one]
  nlinarith

end OAI.SevenEighths.CenteredMomentFirstSecondLossParameters

namespace OAI.SevenEighths.CenteredMomentFirstMixedAllowance
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentCompleteCommon CenteredMomentCanonicalFirst
open CenteredMomentRankinRadical CenteredMomentFirstCanonicalAllowance

def allowance (C D:EisIdeal)(Z:ℝ):ℝ:=
  max (3*Real.logb Z 𝒩 C-5*Real.logb Z 𝒩 D-
    Real.logb Z 𝒩 ⟮activeConductor C D⟯) 0/6

def extractedAllowance (I J:EisIdeal)(Z:ℝ):ℝ:=
  max (3*Real.logb Z 𝒩 (commonPart I J)-
    5*Real.logb Z 𝒩 (commonPart J I)-
    Real.logb Z 𝒩 ⟮activeConductor I J⟯) 0/6

variable (C D:EisIdeal)

lemma allowance_nonneg (Z:ℝ):0≤allowance C D Z:=by
  unfold allowance;positivity

lemma actual_allowance_sum (hC:Supported C)(hD:Supported D)
    (hCD:CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)(Z:ℝ)(hZ:1<Z):
    allowance C D Z+
      max (3*Real.logb Z 𝒩 D-5*Real.logb Z 𝒩 C-
        Real.logb Z 𝒩 ⟮activeConductor C D⟯) 0/6≤
      Real.logb Z 𝒩 C+Real.logb Z 𝒩 D-
        2*Real.logb Z 𝒩 (commonRadical C D)-
        Real.logb Z 𝒩 ⟮activeConductor C D⟯:=
  actual_canonical_common_support_allowance C D hC hD hCD Z hZ

end OAI.SevenEighths.CenteredMomentFirstMixedAllowance
