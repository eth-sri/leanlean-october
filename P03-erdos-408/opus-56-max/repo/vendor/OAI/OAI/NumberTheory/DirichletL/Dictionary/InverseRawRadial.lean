module

public import OAI.NumberTheory.DirichletL.Inversion.InitialDetectorSource
public import OAI.NumberTheory.DirichletL.Inversion.SecondChildWindows

public section

namespace OAI

open scoped SchwartzMap ContDiff

namespace SevenEighths.DetectorDictionaryInverseRawRadial

theorem exists_raw_radial_majorant :
    ∃Φ : 𝓢(ℝ,ℂ),HasCompactSupport Φ ∧
      (∀x,0≤(Φ x).re) ∧ ∀x∈Set.Icc 0 1,Φ x=1 := by
  have hsub : Set.Icc (0:ℝ) 1⊆Set.Ioo (-1) 2 := by
    grind
  obtain ⟨f,hf,_,hs,hone⟩:=exists_contDiff_support_eq_eq_one_iff
    (n:=⊤) isOpen_Ioo isClosed_Icc hsub
  let v : ℝ→ℂ:=fun x=>(f x ^2:ℝ)
  have hv : ContDiff ℝ ∞ v:=Complex.ofRealCLM.contDiff.comp
    ((by simpa using hf : ContDiff ℝ ∞ f).pow 2)
  have hsupp : Function.support v⊆Set.Icc (-1) 2 := by
    intro x hx
    have hn : x∈Function.support f := by
      intro hz
      exact hx (by simp [v,hz])
    grind
  have hvc:=HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  refine ⟨hvc.toSchwartzMap hv,hvc,?_,?_⟩
  · intro x
    change 0≤ f x ^2
    positivity
  · intro x hx
    change ((f x ^2:ℝ):ℂ)=1
    rw [(hone x).mp hx]
    norm_num
