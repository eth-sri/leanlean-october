module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceOriginalData
public import OAI.NumberTheory.DirichletL.Moments.CommonRawScale

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstAllocationGaussEnergy

open HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstAmplificationChoice CenteredMomentFirstPhysicalSource CenteredMomentSourceRow CenteredMomentCommonAllocationSum CenteredMomentSourceLiveColumn CenteredMomentCommonRawScale CenteredMomentAddedZeroUniform CenteredMomentGaussEnergy CenteredMomentSmoothedWindowEnergy CenteredMomentOriginalChildEnergy CenteredMomentHeckeColumnWindow

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

section
variable (D : OriginalData ι)

def commonEnergy (C : Ideal O) (hC : Supported C)
    (τ) (t) (L) (W : 𝓢(ℝ,ℂ)) (K)  :=
  ∑' z : O, ‖commonGauss D C hC τ t L z‖^2 *
    (W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re

section
variable (C L : Ideal O) (B : actualAllocations D.S C) (τ : Character) (t : ℝ) (W : 𝓢(ℝ,ℂ)) (K : ℝ)

def allocatedEnergy  :=
  (sourceGaussEnergy (allocatedData D C L B).columns
    (allocatedData D C L B).beta (heightCoeff τ t) W K).re

lemma allocated_hasSum (hK : 0<K) :
    HasSum (fun z =>
      ‖gaussPolynomial Finset.univ (sourceGenerator (allocatedData D C L B).columns)
        (sourceGenerator_supported _) (fun I => (allocatedData D C L B).beta I * heightCoeff τ t I) z‖^2 *
      (W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re)
      (allocatedEnergy D C L B τ t W K) :=
  gaussEnergy_hasSum_re _ _ _ _ W K hK

end

def rawVolume  :=
  D.X₁*D.X₂/(Ideal.absNorm D.B₁ *Ideal.absNorm D.B₂) * ∏ i,D.lengths i

lemma allocated_rawVolume_mul (C L)
    (B) (hB₁ : D.B₁≠0) (hB₂ : D.B₂≠0) :
    rawVolume (allocatedData D C L B) * rawReduction B.val D.lengths = rawVolume D := by
  have hB := (allocation_data D.S C B.val (Finset.mem_filter.mp B.property).1).1
  have hv := show remainingRaw B.val (D.X₁*D.X₂ /((Ideal.absNorm D.B₁:ℝ)*Ideal.absNorm D.B₂)) D.lengths= D.X₁*D.X₂ /((Ideal.absNorm (D.B₁*B.val (Sum.inr 0)):ℝ)*Ideal.absNorm (D.B₂*B.val (Sum.inr 1))) * ∏ i : OAI.SevenEighths.CenteredMomentCommonProfile.liveIndices B.val,D.lengths i by
      unfold remainingRaw plainNorm
      simp only [map_mul,Nat.cast_mul]
      ring
  change _ = rawVolume (allocatedData D C L B) at hv
  rw [← hv]
  exact raw_scale_identity B.val hB _ D.lengths

end

def frozenControl (B : Tuple ι) (M : ι → ℝ)  :=
  ∏ i∈Finset.univ.filter (fun i => B (Sum.inl i)≠1),M i

theorem normalized_common_energy_allocation (D : OriginalData ι)
    (hS : ∀ i,∀ I∈D.S i,I≠0) (hp : ∀ i,∀ I∈D.S (Sum.inl i),Prime I)
    (C : Ideal O) (hC : Supported C) (hseed : D.s∣C)
    (τ) (t) (L) (W) (K) (hK : 0<K)
    (hW : ∀ z : O,0≤(W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re)
    (hX₁ : 0<D.X₁) (hX₂ : 0<D.X₂) (hB₁ : D.B₁≠0) (hB₂ : D.B₂≠0)
    (hP : ∀ i,0<D.lengths i) :
    commonEnergy D C hC τ t L W K / rawVolume D ≤
      (actualAllocations D.S C).card * ∑ B : actualAllocations D.S C,
        ‖frozenCoefficient B.val C D.R D.nu D.slot D.lengths‖^2/rawReduction B.val D.lengths *
          (allocatedEnergy D C L B τ t W K/rawVolume (allocatedData D C L B)) := by
  have hV := show 0<rawVolume D by
      apply mul_pos (div_pos (mul_pos hX₁ hX₂) _)
        (Finset.prod_pos (fun i _ => hP i))
      exact mul_pos (CenteredMomentFirstScale.norm_pos _ hB₁) (CenteredMomentFirstScale.norm_pos _ hB₂)
  apply (div_le_div_of_nonneg_right
        (show commonEnergy D C hC τ t L W K ≤ ((actualAllocations D.S C).card:ℝ) * ∑ B : actualAllocations D.S C, ‖frozenCoefficient B.val C D.R D.nu D.slot D.lengths‖^2 * allocatedEnergy D C L B τ t W K by
            unfold commonEnergy
            apply Real.tsum_le_of_sum_le (fun z => mul_nonneg (sq_nonneg _) (hW z))
            intro rows
            calc
              _ ≤ ∑ z∈rows, (actualAllocations D.S C).card * ∑ B : actualAllocations D.S C,
                  ‖frozenCoefficient B.val C D.R D.nu D.slot D.lengths‖^2 *
                    (‖gaussPolynomial Finset.univ (sourceGenerator (allocatedData D C L B).columns)
                      (sourceGenerator_supported _) (fun I => (allocatedData D C L B).beta I * heightCoeff τ t I) z‖^2 *
                    (W _).re) := by
                apply Finset.sum_le_sum
                intro z hz
                rw [common_gauss_allocation D hS hp C hC hseed τ t L z]
                simpa only [Finset.card_univ,Fintype.card_coe,norm_mul,mul_pow,Finset.sum_mul,mul_assoc] using mul_le_mul_of_nonneg_right
                      (CubicEisenstein.norm_sum_sq_le_card Finset.univ
                        (fun B =>
                          frozenCoefficient B.val C D.R D.nu D.slot D.lengths *
                            gaussPolynomial Finset.univ (sourceGenerator (allocatedData D C L B).columns)
                              (sourceGenerator_supported _) (fun I => (allocatedData D C L B).beta I * heightCoeff τ t I) z))
                      (hW z)
              _ = (actualAllocations D.S C).card * ∑ B : actualAllocations D.S C,
                  ‖frozenCoefficient B.val C D.R D.nu D.slot D.lengths‖^2 *
                    ∑ z∈rows, ‖gaussPolynomial Finset.univ (sourceGenerator (allocatedData D C L B).columns)
                      (sourceGenerator_supported _) (fun I => (allocatedData D C L B).beta I * heightCoeff τ t I) z‖^2 *
                      (W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re := by
                rw [← Finset.mul_sum,Finset.sum_comm]
                simp only [Finset.mul_sum]
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
                apply Finset.sum_le_sum
                intro B hB
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
                exact sum_le_hasSum rows (fun z _ => mul_nonneg (sq_nonneg _) (hW z))
                  (allocated_hasSum D C L B τ t W K hK)) hV.le).trans_eq
  rw [mul_div_assoc,Finset.sum_div]
  apply congrArg (fun x : ℝ => (actualAllocations D.S C).card *x)
  apply Finset.sum_congr rfl
  intro B hB
  have hR := rawReduction_pos B.val
    (allocation_data D.S C B.val (Finset.mem_filter.mp B.property).1).1 D.lengths hP
  rw [show rawVolume (allocatedData D C L B) = rawVolume D / rawReduction B.val D.lengths by
      have hr := rawReduction_pos B.val
        (allocation_data D.S C B.val (Finset.mem_filter.mp B.property).1).1 D.lengths hP
      grind [allocated_rawVolume_mul]]
  field_simp
