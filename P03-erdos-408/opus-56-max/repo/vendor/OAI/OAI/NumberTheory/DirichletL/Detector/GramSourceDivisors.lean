module

public import OAI.NumberTheory.DirichletL.Detector.GramCommonEnergy
public import OAI.NumberTheory.DirichletL.Detector.GramIdealMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

open ProbePhysical CanonicalQuadraticSieve CompletedGauss RayFourExpansion CenteredMomentMobiusRegroup UniqueFactorizationMonoid

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable (W : ℝ→ℂ) (hW : HasCompactSupport W) (Y : ℝ) (hY : 0<Y) (C : SupportedIdeal)

def sourceDivisors : Finset SupportedIdeal :=
  (divisorPool (lowGaussColumns W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY)) Subtype.val).preimage
    Subtype.val Subtype.val_injective.injOn

lemma sourceDivisors_mem (D) :
    D∈sourceDivisors W hW Y hY C ↔
      D.val∈divisorPool (lowGaussColumns W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY)) Subtype.val := Finset.mem_preimage

end

def sourceDivisorUnion (F : Finset SupportedIdeal) (W : ℝ→ℂ) (hW : HasCompactSupport W) (Y : ℝ) (hY : 0<Y)  :=
  F.biUnion (sourceDivisors W hW Y hY)

section
variable (W : ℝ→ℂ) (hW : HasCompactSupport W) (Y : ℝ) (hY : 0<Y) (C : SupportedIdeal)

def sourceMobiusWeight (D)  :=
  if D∈sourceDivisors W hW Y hY C then (moebius D.val:ℂ) else 0

lemma sourceDivisors_sum (f : Id→ℂ) :
    ∑D∈sourceDivisors W hW Y hY C,f D.val =
      ∑D∈divisorPool (lowGaussColumns W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY)) Subtype.val,f D := by
  apply Finset.sum_bij (fun D _=>D.val)
  · grind [sourceDivisors_mem]
  · simp
  · intro D hD
    refine ⟨⟨D,divisorPool_supported _ _ hD⟩,?_,rfl⟩
    exact (sourceDivisors_mem W hW Y hY C _).mpr hD
  simp

end

lemma sourceMobiusWeight_rectangle (F) (W) (hW : HasCompactSupport W)
    (Y) (hY : 0<Y) (C) (hC : C∈F) (f : SupportedIdeal→ℂ) :
    ∑D∈sourceDivisorUnion F W hW Y hY,sourceMobiusWeight W hW Y hY C D*f D =
      ∑D∈sourceDivisors W hW Y hY C,(moebius D.val:ℂ)*f D := by
  rw [←Finset.sum_subset (show sourceDivisors W hW Y hY C⊆sourceDivisorUnion F W hW Y hY from
    fun D hD=>Finset.mem_biUnion.mpr ⟨C,hC,hD⟩) (by intro D hD hn;simp only [sourceMobiusWeight,ite_eq_right hn,zero_mul])]
  exact Finset.sum_congr rfl (fun D hD=>by rw [sourceMobiusWeight,ite_eq_left hD])

theorem originalCommonBlock_eq_rectangle (S : Finset Id) (hS : ∀p∈S,p.IsMaximal)
    (hbad : fixedBadPrimes⊆S) (σ) (F) (C) (hC : C∈F)
    (k) (W) (hW : HasCompactSupport W) (Y Q) (hY : 0<Y) (hQ : 0<Q)
    (U) (v) :
    originalCommonBlock S hS σ C k W hW Y Q hY U v=
      ∑D∈sourceDivisorUnion F W hW Y hY,sourceMobiusWeight W hW Y hY C D*
        canonicalLatticeBlock S hS σ C k (primaryGenerator D.val) W U v
          (Ideal.absNorm (Ideal.span {k.val}) /(Y^2/Q /gramIdealNorm C))
          (Y/(gramIdealNorm C*gramIdealNorm D)) := by
  rw [sourceMobiusWeight_rectangle F W hW Y hY C hC, originalCommonBlock_eq_lattice S hS hbad σ C k W hW Y Q hY hQ U v, ←sourceDivisors_sum W hW Y hY C]
  apply Finset.sum_congr rfl
  intro D hD
  congr 1
  rw [frequencyScale_ratio]
  congr 1
  simp only [commonResidualScale,gramIdealNorm,div_div]
