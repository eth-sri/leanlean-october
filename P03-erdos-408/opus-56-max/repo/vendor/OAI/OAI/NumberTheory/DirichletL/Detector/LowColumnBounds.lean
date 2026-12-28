module

public import OAI.NumberTheory.DirichletL.Detector.LowGaussEnergy

@[expose] public noncomputable section

namespace OAI

open CompletedGauss

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalQuadraticSieve RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable (W1 : ℝ→ℂ) (hW1 : HasCompactSupport W1) (Y : ℝ) (hY : 0<Y)

def lowGaussColumns  :=
  ((idealWindow_finite_support W1 hW1 Y hY).preimage
    (f:=fun s : {I : Id // Supported I}=>s.val) Subtype.val_injective.injOn).toFinset

lemma lowGaussColumns_mem
    (s) :
    s∈lowGaussColumns W1 hW1 Y hY ↔ W1 (Ideal.absNorm s.val /Y)≠0 := by
  simp only [lowGaussColumns,Set.Finite.mem_toFinset,Set.mem_preimage,Function.mem_support]

end

lemma lowRayAmplitude_source_columns (C) (W1)
    (hW1 : HasCompactSupport W1) (Y) (hY : 0<Y) (σ) (v) (m) :
    lowRayAmplitude C W1 Y σ m v=
      CenteredMomentGaussEnergy.gaussPolynomial (lowGaussColumns W1 hW1 Y hY)
        (fun s=>primaryGenerator s.val)
        (fun s=>(supported_span_primaryGenerator_iff s.val).mpr s.property)
        (lowGaussColumn C W1 Y σ v) (-m) := by
  unfold lowRayAmplitude
  rw [tsum_eq_sum (s:=lowGaussColumns W1 hW1 Y hY) (fun s hs=>by
    simp only [lowAdditiveCoefficient_outer_zero C W1 Y s m v (by simpa only [lowGaussColumns_mem,not_not] using hs),ite_self])]
  unfold CenteredMomentGaussEnergy.gaussPolynomial
  exact Finset.sum_congr rfl (fun s _=>by
      unfold lowGaussColumn OAI.SevenEighths.CenteredMomentGaussEnergy.gaussRow
      rw [congrArg Ideal.absNorm ((primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property)).1)]
      split_ifs
      · rw [lowAdditiveCoefficient_eq]
        ring
      · simp)

lemma lowGaussColumns_card (W1 : ℝ→ℂ) (hW1 : HasCompactSupport W1) (Y : ℝ) (hY : 1≤Y)
    (a b : ℝ) (hW : Function.support W1⊆Set.Icc a b) :
    ((lowGaussColumns W1 hW1 Y (lt_of_lt_of_le zero_lt_one hY)).card:ℝ)≤128*max 1 b*Y := by
  let F := lowGaussColumns W1 hW1 Y (lt_of_lt_of_le zero_lt_one hY)
  have hh := DescentFiberCost.finite_ideal_count_real (F.image Subtype.val) (max 1 b*Y) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hY)
    (by intro I hI;obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hI;exact s.property.1)
    (by
      intro I hI
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hI
      exact ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one hY)).mp ((hW ((lowGaussColumns_mem W1 hW1 Y _ s).mp hs)).2)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans zero_le_one hY)))
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hh
  linarith
