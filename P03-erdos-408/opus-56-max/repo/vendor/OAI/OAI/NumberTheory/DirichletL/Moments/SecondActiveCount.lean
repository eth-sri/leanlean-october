module

public import OAI.NumberTheory.DirichletL.Moments.ActiveSource
public import OAI.NumberTheory.DirichletL.Moments.RankinScale
public import OAI.NumberTheory.DirichletL.Moments.SecondSourceMask

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondActiveCount

open CenteredMomentSourceRow CenteredMomentActiveSource CenteredMomentFirstSectors CenteredMomentCompleteCommon CenteredMomentRankinRadical

local notation "O" => ActualEisensteinCubic.O

variable (S : Finset (Ideal O)) (β : Ideal O→ℂ)

section
variable (Y : ℝ)

def commonShell  :=
  (commonLabels (supportedColumns (activeSource S β)) (supportedColumns (activeSource S β))).filter
    (fun p=> Ideal.absNorm (commonRadical p.1 p.2) ≤Y)

def partitionLabels :
    Finset ((Ideal O×Ideal O)×Finset (Ideal O)) :=
  (commonShell S β Y).biUnion (fun p=>(IdealMobiusDivisorSum.primeSupport (commonRadical p.1 p.2)).powerset.image
    (fun U=>(p,U)))

theorem mem_partitionLabels
    (p) :
    p∈partitionLabels S β Y ↔ p.1∈commonShell S β Y ∧
      p.2⊆IdealMobiusDivisorSum.primeSupport (commonRadical p.1.1 p.1.2) := by
  simp only [partitionLabels,Finset.mem_biUnion,Finset.mem_image,Finset.mem_powerset]
  grind

end

theorem active_common_data (s)
    (hs : Squarefree s) (hmask : ∀I∈S,β I≠0 → s∣I) (Y)
    (p) (hp : p∈commonShell S β Y) :
    p.1≠0 ∧ p.2≠0 ∧ CompletedGauss.primeSupport p.1=CompletedGauss.primeSupport p.2 ∧
      s∣p.1 ∧ s∣p.2 := by
  obtain ⟨I,hi,J,hj,hIs,hJs,hβi,hβj,hC,hD⟩ := commonLabel_witnesses S β p.1 p.2 ((Finset.mem_filter.mp hp).1)
  have hsR := old_mask_dvd_commonRadical s I J hs hIs.1 hJs.1 (hmask I hi hβi) (hmask J hj hβj)
  refine ⟨hC ▸ commonPart_ne_zero I J,hD ▸ commonPart_ne_zero J I,?_,?_,?_⟩
  · rw [←hC,←hD]
    exact commonParts_equal_support I J
  · rw [←hC]
    exact hsR.trans (commonRadical_dvd_commonPart I J)
  · rw [←hD]
    rw [show commonRadical I J=commonRadical J I by
        unfold commonRadical
        rw [Finset.inter_comm]] at hsR
    exact hsR.trans (commonRadical_dvd_commonPart J I)
