module

public import OAI.NumberTheory.DirichletL.Inversion.InitialPhysicalSlots
public import OAI.NumberTheory.DirichletL.Inversion.SecondChildWindows
public import OAI.NumberTheory.DirichletL.Hecke.DetectorFiberPartition

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseRawRadial
open scoped Classical SchwartzMap ContDiff

theorem exists_raw_radial_majorant :
    ∃Φ : 𝒮ℂ,HasCompactSupport (Φ:ℝ→ℂ) ∧
      (∀x,0≤(Φ x).re) ∧ (∀x∈Set.Icc (0:ℝ) 1,Φ x=1) := by
  have hsub : Set.Icc (0:ℝ) 1⊆Set.Ioo (-1) 2 := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  obtain ⟨f,hf,_,hs,hone⟩:=exists_contDiff_support_eq_eq_one_iff
    (n:=⊤) isOpen_Ioo isClosed_Icc hsub
  let v : ℝ→ℂ:=fun x=>(f x^2:ℝ)
  have hv :=Complex.ofRealCLM.contDiff.comp
    <| (by simpa using hf : ContDiff ℝ ∞ f).pow 2
  have hsupp : Function.support v⊆Set.Icc (-1) 2 := by
    intro x hx
    have hn : x∈Function.support f := fun hz => hx <| by simp [v,hz]
    rw [hs] at hn
    exact ⟨hn.1.le,hn.2.le⟩
  have hvc:=HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  refine ⟨hvc.toSchwartzMap hv,hvc,?_,?_⟩
  · intro x
    change 0≤f x^2
    positivity
  · intro x hx
    change ((f x^2:ℝ):ℂ)=1
    rw [hone x |>.mp hx]
    norm_num

end OAI.SevenEighths.DetectorDictionaryInverseRawRadial

namespace OAI.SevenEighths.DetectorDictionaryInverseMarkedPadding
open scoped Classical SchwartzMap
open HeckeFamily

def radialMajorant : 𝒮ℂ :=
  Classical.choose DetectorDictionaryInverseRawRadial.exists_raw_radial_majorant

theorem radialMajorant_nonneg (x : ℝ) : 0≤(radialMajorant x).re :=
  Classical.choose_spec DetectorDictionaryInverseRawRadial.exists_raw_radial_majorant |>.2.1 x

theorem radialMajorant_one (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) : radialMajorant x=1 :=
  Classical.choose_spec DetectorDictionaryInverseRawRadial.exists_raw_radial_majorant |>.2.2 x hx

end OAI.SevenEighths.DetectorDictionaryInverseMarkedPadding

namespace OAI.SevenEighths.DetectorDictionaryInverseRawRealRadial
open scoped Classical SchwartzMap ContDiff
open InverseInitialConjugateEnergy ConcreteTraceCRT

theorem exists_real_raw_radial_majorant:
    ∃Φ:𝒮ℂ,HasCompactSupport (Φ:ℝ→ℂ) ∧
      (∀x,0≤(Φ x).re) ∧ (∀x,(Φ x).im=0) ∧
      (∀x∈Set.Icc (0:ℝ) 1,Φ x=1):=by
  have hsub:Set.Icc (0:ℝ) 1⊆Set.Ioo (-1) 2:=by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  obtain ⟨f,hf,_,hs,hone⟩:=exists_contDiff_support_eq_eq_one_iff
    (n:=⊤) isOpen_Ioo isClosed_Icc hsub
  let v:ℝ→ℂ:=fun x=>(f x^2:ℝ)
  have hv :=Complex.ofRealCLM.contDiff.comp
    <| (by simpa using hf:ContDiff ℝ ∞ f).pow 2
  have hsupp:Function.support v⊆Set.Icc (-1) 2:=by
    intro x hx
    have hn:x∈Function.support f:=fun hz => hx <| by simp [v,hz]
    rw [hs] at hn
    exact ⟨hn.1.le,hn.2.le⟩
  have hvc:=HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  refine ⟨hvc.toSchwartzMap hv,hvc,?_,?_,?_⟩
  · intro x
    change 0≤f x^2
    positivity
  · intro x
    exact Complex.ofReal_im _
  · intro x hx
    change ((f x^2:ℝ):ℂ)=1
    rw [hone x |>.mp hx]
    norm_num

theorem smoothedEnergy_eq_complex_norm (Φ:𝒮ℂ)
    (hΦ:∀x,0≤(Φ x).re)(hreal:∀x,(Φ x).im=0)
    (H:ℝ)(hH:0<H)(f:HeckeO→ℂ):
    smoothedEnergy Φ H f=
      ‖∑'u:HeckeO,Φ (‖eisEmbedding u‖^2/H)*(‖f u‖^2:ℝ)‖:=by
  rw [real_smoothed_sum_eq Φ (fun x _=>hreal x) hH,
    Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg <| smoothedEnergy_nonneg Φ (fun x _=>hΦ x) hH f]

end OAI.SevenEighths.DetectorDictionaryInverseRawRealRadial
