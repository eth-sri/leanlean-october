module

public import OAI.NumberTheory.DirichletL.Detector.SourceAmplitudeClasses
public import OAI.NumberTheory.DirichletL.Detector.CentralClassPartition

public section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeInverseAmplification HeckeDetectorPhysicalSelection HeckeDetectorAmplitudeFirst HeckeDetectorFiberPartition

local notation "O" => HeckeFamily.O

variable (M : Ideal O)

variable (H : Subgroup (O ⧸ M)ˣ)

variable {N : ℕ} (ell : Fin N→ℝ) (W : Fin N→ℝ→ℂ) (Z d b : ℝ)

lemma source_physical_amplitude (z) (hZ : 0<Z) (hd : d≠0) (u) (j) :
    physical M H (fun u : FreeRow=>u.val) W (fun _=>b) (fun j=>ell j/d) (fun _=>z) (Z^d) u j=
      HeckePrimeRow.canonicalPrimeAmplitude M H u.val (W j) b (Z^ ell j) z := by
  unfold physical
  rw [physical_slot_scale ell Z d hZ hd j]

lemma source_amplitude_class_mean (a mesh) (z) (hZ : 0<Z) (hd : d≠0) (hm : 0<mesh)
    (rows) (bin)
    (u)
    (hu : u∈amplitudeRows rows Finset.univ (Z^d) ((2*a-1)/2) mesh hm (fun j=>ell j/d)
      (physical M H (fun u : FreeRow=>u.val) W (fun _=>b) (fun j=>ell j/d) (fun _=>z) (Z^d)) bin) :
    weightedMean Finset.univ (fun j=>ell j/d)
      (fun j=>HeckePrimeAmplitudeBins.amplitude (Z^ ell j) (a-1/2) mesh
        (HeckePrimeRow.canonicalPrimeAmplitude M H u.val (W j) b (Z^ ell j) z))=
      classMean Finset.univ ((2*a-1)/2) mesh (fun j=>ell j/d) bin := by
  rw [← show rowMean Finset.univ (Z^d) ((2*a-1)/2) mesh (fun j=>ell j/d) (physical M H (fun u : FreeRow=>u.val) W (fun _=>b) (fun j=>ell j/d) (fun _=>z) (Z^d)) u= weightedMean Finset.univ (fun j=>ell j/d) (fun j=>HeckePrimeAmplitudeBins.amplitude (Z^ ell j) (a-1/2) mesh (HeckePrimeRow.canonicalPrimeAmplitude M H u.val (W j) b (Z^ ell j) z)) by
      unfold rowMean
      simp_rw [physical_slot_scale ell Z d hZ hd,source_physical_amplitude M H ell W Z d b z hZ hd]
      grind]
  exact rowMean_eq rows Finset.univ (Z^d) ((2*a-1)/2) mesh hm (fun j=>ell j/d) _ bin u hu
