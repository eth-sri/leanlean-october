module

public import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyChosenData
public import OAI.NumberTheory.DirichletL.Detector.DetectorInverseFields
public import OAI.NumberTheory.DirichletL.Detector.DetectorPlainMarkedFineField
public import OAI.NumberTheory.DirichletL.Detector.DetectorPlainUnmarkedRestrictedField
public import OAI.NumberTheory.DirichletL.Energy.CappedWidthInduction

@[expose] public noncomputable section

namespace OAI

open scoped ComplexConjugate

namespace SevenEighths.ProbeFinalAssemblyCertifiedBands

open ProbeFinalAssembly Parameters CenteredMomentEnergyCappedWidthInduction CenteredMomentEnergyWidthRanges CenteredMomentEnergyWidthSchedule CenteredMomentDetectorPlainMomentParameters

def detectorMesh (Δ t) :=fineMesh 2 0 1 (3/4+2*Δ) (t/4)

lemma detectorMesh_pos {Δ t }(hΔ:0<Δ)(ht:0<t):0<detectorMesh Δ t :=(bounds 2 (finalSourceCap 2 0 1 (t/4)) (3/4+2*Δ) (t/4)
    (by norm_num) (sourceCap_nonneg 2 0 1 (by norm_num) (by norm_num) _)
    (by linarith) (by positivity)).2.2.2.2.1

def DetectorCertifiedBands :=
  ∀_hβ: 7/8 <HeckeZeroSupremum.beta,
  ∀D:HighData (HeckeZeroSupremum.beta-7/8),
    (∀j,D.ell j≤detectorMesh (HeckeZeroSupremum.beta-7/8) D.t/200)→
  ∀F:SourceData D,∀bΦ:ℝ,0<bΦ→
    CertifiedBand (α:=Fin D.N) F.modulus ⊤ le_top (fun x=>conj (F.W x))
      2 (1/4) (9/4) bΦ 0 1 (33/50) (33/50) 2 (kappaPlain D) (stageError D)
      (count 2 (stageError D))
