module

public import OAI.NumberTheory.DirichletL.Moments.SecondBlockAggregate
public import OAI.NumberTheory.DirichletL.Moments.SecondRetainedWidth

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondLiveBlock

open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondBlockAggregate CenteredMomentSecondRetainedAggregate CenteredMomentSecondPhysicalBlock CenteredMomentSecondSectorRetained CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst CenteredMomentSecondRetainedRows CenteredMomentSectorLocalization CenteredMomentHeckeColumnWindow CenteredMomentSecondLocalization CenteredMomentActiveSource

local notation "O" => HeckeFamily.O

section
variable (η : Character) (S : Finset (Ideal O)) (β : Ideal O→ℂ)

def liveLabels:Finset (ActiveLabel S β):=
  Finset.univ.filter (fun p=>idealCoeff η p.val.1≠0 ∧ idealCoeff η p.val.2≠0)

lemma mem_liveLabels (p):
    p∈liveLabels η S β ↔ idealCoeff η p.val.1≠0 ∧ idealCoeff η p.val.2≠0 :=by
  simp only [liveLabels,Finset.mem_filter,Finset.mem_univ,true_and]

end

section
variable (C D : Ideal O) (U : Finset (CommonIndex C D)) (R : ℝ) (rows : Finset O)

def liveRows:Finset O:=
  rows.filter (fun z=>retainedWeight R
    (normValue (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U *z))≠0)

section
variable (z : O) (hz : z∈liveRows C D U R rows)
include hz

lemma liveRows_weight:
    retainedWeight R (normValue (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U *z))≠0:=
  (Finset.mem_filter.mp hz).2

lemma liveRows_geometry:
    0<R ∧ z≠0 ∧ 1≤normValue z ∧ normValue z≤
      4*R/(normValue (commonFrequencyGenerator C D)*normValue (nonunitFrequencyGenerator C D U)):=by
  obtain ⟨hr,hg,hv,hz0,h1,hbound,hmax⟩:=CenteredMomentSecondRetainedWidth.retained_geometry R
    (commonFrequencyGenerator C D) (nonunitFrequencyGenerator C D U) z
    (liveRows_weight C D U R rows z hz)
  grind

end

end

variable (η : Character) (t : ℝ) (S : Finset (Ideal O)) (β : Ideal O→ℂ)

lemma physicalBlock_live_rows
    (C D:Ideal O) (hC:Supported C) (hD:Supported D) (U)
    (R) (rows:Finset O) (W) (K) (n):
    physicalBlock η t S β C D hC hD U R rows W K n=
      physicalBlock η t S β C D hC hD U R (liveRows C D U R rows) W K n :=by
  unfold physicalBlock liveRows
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hr:retainedWeight R
      (normValue (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U *z))=0
  · simp only [hr,ne_eq,not_true_eq_false,physicalKernel,Complex.ofReal_zero,
      mul_zero,zero_mul,Finset.sum_const_zero,ite_self]
  grind

theorem original_live_blocks (W)
    (K Tsec Z ξ H:ℝ) (hK:0<K)
    (hH:∀I∈S,β I≠0 → (Ideal.absNorm I:ℝ)≤H):
    secondRetainedEnergy η t S β W K Tsec Z ξ=
      ∑p∈liveLabels η S β,heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)*
        ∑U:Finset (CommonIndex p.val.1 p.val.2),
          ∑n:SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H,
            physicalBlock η t (activeSource S β) β p.val.1 p.val.2
              (commonLabels_supported (activeSource S β) _ _ p.property).1
              (commonLabels_supported (activeSource S β) _ _ p.property).2 U
              (frequencyRadius Tsec Z ξ)
              (liveRows p.val.1 p.val.2 U (frequencyRadius Tsec Z ξ)
                (retainedRows (frequencyRadius Tsec Z ξ)
                  (commonFrequencyGenerator p.val.1 p.val.2*nonunitFrequencyGenerator p.val.1 p.val.2 U)))
              W K (fun i=>(n i:ℤ)) :=by
  rw [show secondRetainedEnergy η t S β W K Tsec Z ξ= ∑p : ActiveLabel S β,heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)* ∑U : Finset (CommonIndex p.val.1 p.val.2), ∑n : SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H, physicalBlock η t (activeSource S β) β p.val.1 p.val.2 (commonLabels_supported (activeSource S β) _ _ p.property).1 (commonLabels_supported (activeSource S β) _ _ p.property).2 U (frequencyRadius Tsec Z ξ) (retainedRows (frequencyRadius Tsec Z ξ) (commonFrequencyGenerator p.val.1 p.val.2*nonunitFrequencyGenerator p.val.1 p.val.2 U)) W K (fun i=>(n i:ℤ)) by
      rw [← show secondRetainedEnergy η t (activeSource S β) β W K Tsec Z ξ= secondRetainedEnergy η t S β W K Tsec Z ξ by
          rw [secondRetainedEnergy_eq_sum,secondRetainedEnergy_eq_sum,supportedColumns_active]
          simp only [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro I hI
          by_cases hi : β I=0
          · simp [hi]
          grind,
        original_retained_energy_GV η t (activeSource S β) β W K Tsec Z ξ hK]
      apply Finset.sum_congr rfl
      intro p hp
      congr 1
      apply Finset.sum_congr rfl
      intro U hU
      rw [actual_GV_finite_rows]
      exact sector_finite_blocks η t S β H hH _ _ _ _ U W K _ hK]
  trans ∑p∈liveLabels η S β,heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)*
    ∑U:Finset (CommonIndex p.val.1 p.val.2),
      ∑n:SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H,
        physicalBlock η t (activeSource S β) β p.val.1 p.val.2
          (commonLabels_supported (activeSource S β) _ _ p.property).1
          (commonLabels_supported (activeSource S β) _ _ p.property).2 U
          (frequencyRadius Tsec Z ξ)
          (retainedRows (frequencyRadius Tsec Z ξ)
            (commonFrequencyGenerator p.val.1 p.val.2*nonunitFrequencyGenerator p.val.1 p.val.2 U))
          W K (fun i=>(n i))
  · symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p hp hn
    rw [show heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)=0 by
        rw [mem_liveLabels] at hn
        push Not at hn
        by_cases hc:idealCoeff η p.val.1=0
        · simp only [heightCoeff,hc,zero_mul]
        · simp only [heightCoeff,hn hc,zero_mul,star_zero,mul_zero],zero_mul]
  grind [physicalBlock_live_rows]
