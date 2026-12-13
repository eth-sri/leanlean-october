module

public import OAI.NumberTheory.DirichletL.Detector.SourceAmplitudeClasses
public import OAI.NumberTheory.DirichletL.Detector.CentralClassPartition
public import OAI.NumberTheory.DirichletL.PrimeRows.NonfloorExponent

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical
open HeckeFamily HeckeInverseAmplification HeckeDetectorPhysicalSelection
open HeckeDetectorAmplitudeFirst HeckeDetectorFiberPartition
variable (M : HeckeIdeal)
variable (H : Subgroup (HeckeO ⧸ M)ˣ)

variable {N : ℕ} (ell : Fin N→ℝ) (W : Fin N→ℝ→ℂ)

lemma source_physical_amplitude
    (Z d b : ℝ) (z : ℂ) (hZ : 0<Z) (hd : d≠0) (u : FreeRow) (j : Fin N) :
    physical M H (fun u : FreeRow=>u.val) W (fun _=>b) (ell ·/d) (fun _=>z) (Z^d) u j=
      HeckePrimeRow.canonicalPrimeAmplitude M H u.val (W j) b (Z^ell j) z := by
  unfold physical
  rw [physical_slot_scale ell Z d hZ hd j]

variable (Z d b a mesh : ℝ) (z : ℂ) (hZ : 0<Z) (hd : d≠0)
include hZ hd

lemma source_rowMean_eq (u : FreeRow) :
    rowMean Finset.univ (Z^d) ((2*a-1)/2) mesh (ell ·/d)
      (physical M H (fun u : FreeRow=>u.val) W (fun _=>b) (ell ·/d) (fun _=>z) <| Z^d) u=
      weightedMean Finset.univ (ell ·/d)
        (fun j=>HeckePrimeAmplitudeBins.amplitude (Z^ell j) (a-1/2) mesh
          <| HeckePrimeRow.canonicalPrimeAmplitude M H u.val (W j) b (Z^ell j) z) := by
  unfold rowMean
  simp_rw [physical_slot_scale ell Z d hZ hd,source_physical_amplitude M H ell W Z d b z hZ hd]
  ring

lemma source_amplitude_class_mean (hm : 0<mesh)
    (rows : Finset FreeRow) (bin : BinLabel (Finset.univ : Finset (Fin N)) ((2*a-1)/2) mesh)
    (u : FreeRow)
    (hu : u∈amplitudeRows rows Finset.univ (Z^d) ((2*a-1)/2) mesh hm (ell ·/d)
      (physical M H (fun u : FreeRow=>u.val) W (fun _=>b) (ell ·/d) (fun _=>z) <| Z^d) bin) :
    weightedMean Finset.univ (ell ·/d)
      (fun j=>HeckePrimeAmplitudeBins.amplitude (Z^ell j) (a-1/2) mesh
        <| HeckePrimeRow.canonicalPrimeAmplitude M H u.val (W j) b (Z^ell j) z)=
      classMean Finset.univ ((2*a-1)/2) mesh (ell ·/d) bin := by
  rw [←source_rowMean_eq M H ell W Z d b a mesh z hZ hd u]
  apply rowMean_eq <;> assumption

end

section
open scoped Classical
open HeckeFamily HeckeInverseAmplification HeckeDetectorBatch HeckeDetectorRawFiber
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO ⧸ M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

def SourceMomentsAt {N : ℕ} (S : HeckeIdeals) (hS : ∀P∈S,Prime P)
    (η : Character) (rows : Finset FreeRow) (ell : Fin N→ℝ) (W : Fin N→ℝ→ℂ)
    (Z d a ε τ dmax b slotMesh binWidth : ℝ) (i : ℕ) (z : ℂ)
    (Δ c κ C height εm : ℝ) : Prop :=
  ∀q : ℝ,∀B : Batch M H (Sum Bool <| RayQuotient.Characters M H) (Fin N)
      (Z^d) a ε (HeckeDetectorAdaptiveCutoff.cutoff (2*a-1) q) (Z^τ) ((Z^d)^(τ/(2*dmax))) i,
    B.rows⊆rows → B.data=sourceMomentData M H hH S hS η →
    B.reverse=sourceMomentReverse M H → B.slots=Finset.univ →
    B.widths=(fun j=>ell j/d) → B.profile=W → B.upper=(fun _=>b) → B.external=(fun _=>z) →
    B.mesh=slotMesh → B.binWidth=binWidth →
    (∀u∈B.rows,∀j,B.family u j=sourceDetectorFamily S hS η u (rayCubeFamily M H hH u) j) →
    ∀bin j J K,∀hne : B.fiberRows bin j J K |>.Nonempty,
      Moments (B.fiber bin j J K hne) Δ c κ C height εm

end
open scoped Classical Topology ContDiff
open HeckeFamily ProbeRaySlots
variable (M : HeckeIdeal) [NeZero M]
variable (H : Subgroup (HeckeO ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

omit [NeZero M] in
lemma nonfloorPoolOutside (S : HeckeIdeals) (N : ℕ) (c b : ℝ) (Y : Fin N→ℝ) :
    ∀j P,P∈pool (RayQuotient.identityClass M H) S c b (Y j) → P.val∉S :=
  fun j P hP=>(mem_pool _ S c b (Y j) P).mp hP |>.2.2.2

end OAI.SevenEighths.ProbeHighRowFamily
