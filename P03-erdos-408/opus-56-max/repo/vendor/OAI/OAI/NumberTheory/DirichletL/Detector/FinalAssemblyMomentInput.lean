module

public import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyData
public import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyMomentMono

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeFinalAssembly

open HeckeFamily ProbePhysical ProbeHighRowFamily Parameters HeckeInverseAmplification

variable {Δ : ℝ} {D : HighData Δ}

def SourceMomentBound (F : SourceData D)
    (counts : CountParameters F.modulus ⊤ D.t) (η)
    (Z τ C height)  :=
  ∀rows,∀d a, 1/200 ≤d → d≤7/8 → 51/100<a → a≤1 →
    (∀u∈rows,u.val≠1 ∧ Z^(1/100:ℝ)≤rowNorm u ∧
      (calibrationForSet F.S F.maximal).residueMonoid u.val≠0 ∧ rowNorm u≤Z^(d-D.t)) →
    ∀i,∀z,z.re=17/50 → |z.im|≤height →
    SourceMomentsAt F.modulus ⊤ le_top F.S F.exclusions.prime η rows D.ell (fun _ y=>(F.w y))
      Z d a D.ε τ (7/8) 2 D.t D.t i z Δ
      (if 2*a-1≤5/6 then counts.cB else counts.cH)
      (if 2*a-1≤5/6 then counts.kB else counts.kH) C height D.t

lemma SourceMomentBound.mono_constant {F : SourceData D}
    {counts : CountParameters F.modulus ⊤ D.t} {η } {Z τ C C' height }
    (hZ : 0≤Z) (h : SourceMomentBound F counts η Z τ C height) (hC : C≤C') :
    SourceMomentBound F counts η Z τ C' height := by
  intro rows d a hd hd' ha ha' hrows i z hz hzh
  exact sourceMomentsAt_mono_constant F.modulus ⊤ le_top F.S F.exclusions.prime η rows D.ell
    (fun _ y=>(F.w y)) Z d a D.ε τ (7/8) 2 D.t D.t i z Δ _ _ C C' height D.t
    hZ hC (h rows d a hd hd' ha ha' hrows i z hz hzh)
