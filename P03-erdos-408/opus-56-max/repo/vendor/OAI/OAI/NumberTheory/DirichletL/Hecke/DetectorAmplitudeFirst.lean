module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorAdaptiveCutoff
public import OAI.NumberTheory.DirichletL.Hecke.DetectorFiberPartition

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckeDetectorAmplitudeFirst

open HeckeDetectorFiberPartition HeckeDetectorPhysicalSelection

section
variable {Row Slot : Type*}

def amplitudeRows (rows : Finset Row) (slots)
    (U cap mesh) (hm : 0<mesh) (widths) (physical : Row→Slot→ℂ)
    (bin : BinLabel slots cap mesh)  :=
  rows.filter (fun u => amplitudeLabel slots U cap mesh hm widths physical u=bin)

def rowMean (slots) (U cap mesh)
    (widths) (physical : Row→Slot→ℂ) (u)  :=
  weightedMean slots widths (fun s => HeckePrimeAmplitudeBins.amplitude (U^ widths s) cap mesh (physical u s))

end

def classMean {Slot } (slots) (cap mesh)
    (widths : Slot→ℝ) (bin)  :=
  weightedMean slots widths (binValue slots cap mesh bin)

theorem rowMean_eq {Row Slot : Type*} (rows : Finset Row) (slots : Finset Slot)
    (U cap mesh) (hm : 0<mesh) (widths : Slot→ℝ) (physical : Row→Slot→ℂ)
    (bin : BinLabel slots cap mesh) (u : Row)
    (hu : u∈amplitudeRows rows slots U cap mesh hm widths physical bin) :
    rowMean slots U cap mesh widths physical u=classMean slots cap mesh widths bin := by
  have he := (Finset.mem_filter.mp hu).2
  unfold rowMean classMean weightedMean
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have hval : HeckePrimeAmplitudeBins.amplitude (U^ widths s) cap mesh (physical u s)=
      binValue slots cap mesh bin s := by
    simpa only [amplitudeLabel,binValue,dite_eq_left hs] using congrArg (fun f : BinLabel slots cap mesh => (f ⟨s,hs⟩).val) he
  grind
