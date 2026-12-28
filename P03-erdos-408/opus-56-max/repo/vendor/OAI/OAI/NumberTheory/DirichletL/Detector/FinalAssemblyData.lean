module

public import OAI.NumberTheory.DirichletL.ParametersFixedSource
public import OAI.NumberTheory.DirichletL.Detector.FinalAssemblySource
public import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyCountParameters

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped ContDiff

namespace SevenEighths.ProbeFinalAssembly

open HeckeFamily ProbePhysical ProbeHighRowFamily Parameters

structure SourceData {Δ : ℝ} (D : HighData Δ) where
  S : Finset (Ideal O)
  exclusions : SourceExclusions S
  maximal : ∀P∈S,P.IsMaximal
  first : FirstTail (4*D.e) S
  w : ℝ→ℝ
  W : SchwartzMap ℝ ℂ
  smooth : ContDiff ℝ ∞ w
  compact : HasCompactSupport w
  support : Function.support w⊆Set.Ioo 1 2
  positive_support : tsupport w⊆Set.Ioi 0
  bounded : ∀x,0≤w x ∧ w x≤1
  nonzero : w≠0
  complex_eq : ∀x,W x=(w x:ℂ)
  complex_nonzero : W≠0
  complex_support : Function.support W⊆Set.Icc 1 2
  real : ∀x,(W x).im=0
  nonnegative : ∀x,0≤(W x).re

section
variable {Δ : ℝ}

theorem exists_source_data (D : HighData Δ) : Nonempty (SourceData D) := by
  obtain ⟨S,_,hS,hfirst,hmax⟩ := exists_fixed_source D.e D.e_pos ∅ (by simp)
  obtain ⟨w,W,hw,hc,hs,hp,hb,hn,he,hWn,hWs,hr,hWpos⟩ := show ∃ (w : ℝ→ℝ) (W : SchwartzMap ℝ ℂ), ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ Function.support w⊆Set.Ioo 1 2 ∧ tsupport w⊆Set.Ioi 0 ∧ (∀x,0≤w x ∧ w x≤1) ∧ w≠0 ∧ (∀x,W x=(w x:ℂ)) ∧ W≠0 ∧ Function.support W⊆Set.Icc 1 2 ∧ (∀x,(W x).im=0) ∧ ∀x,0≤(W x).re by
      obtain ⟨w,W,hw,hc,hs,hb,hv,hn,he,hWn,hWs,hr,hp⟩ := show ∃ (w : ℝ→ℝ) (W : SchwartzMap ℝ ℂ), ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ Function.support w ⊆ Set.Ioo 1 2 ∧ (∀ x,0≤w x ∧ w x≤1) ∧ w (3/2)=1 ∧ w≠0 ∧ (∀ x,W x=(w x:ℂ)) ∧ W≠0 ∧ Function.support W ⊆ Set.Icc 1 2 ∧ (∀x,(W x).im=0) ∧ ∀x,0≤(W x).re by
          obtain ⟨w,hs,hc,hw,hr,hval⟩ := exists_contDiff_tsupport_subset
            (n:=⊤) (E:=ℝ) (s:=Set.Ioo 1 2) (x:=3/2)
            (Ioo_mem_nhds (by norm_num) (by norm_num))
          let f : ℝ→ℂ := fun x=>(w x:ℂ)
          have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hw
          let W : SchwartzMap ℝ ℂ := (hc.comp_left (show (fun x:ℝ=>(x:ℂ)) 0=0 by simp)).toSchwartzMap hf
          have hne : w≠0 := by intro hz;have := congrFun hz (3/2);simp [hval] at this
          refine ⟨w,W,hw,hc,(subset_tsupport w).trans hs,fun x=>hr ⟨x,rfl⟩,hval,hne,
            fun _=>rfl,?_,?_,fun _=>rfl,?_⟩
          · intro hz
            apply hne
            funext x
            have h := congrArg (fun F => (F x).re) hz
            exact h
          · intro x hx
            exact Set.Ioo_subset_Icc_self (hs (subset_tsupport w (by
                intro h
                apply hx
                change (w x:ℂ)=0
                rw [h]
                rfl)))
          · intro x
            exact (hr ⟨x,rfl⟩).1
      refine ⟨w,W,hw,hc,hs,?_,hb,hn,he,hWn,hWs,hr,hp⟩
      intro x hx
      exact lt_of_lt_of_le (by norm_num) ((closure_minimal (hs.trans Set.Ioo_subset_Icc_self) isClosed_Icc) hx).1
  exact ⟨⟨S,hS,hmax,hfirst,w,W,hw,hc,hs,hp,hb,hn,he,hWn,hWs,hr,hWpos⟩⟩

def SourceData.modulus {D : HighData Δ} (F : SourceData D)  := ∏P∈F.S,P

end

instance {Δ : ℝ} {D : HighData Δ} (F : SourceData D) : NeZero F.modulus :=
  ⟨fixedPrimeProduct_ne_zero F.S F.exclusions.prime⟩

instance {Δ : ℝ} {D : HighData Δ} (F : SourceData D) : Finite (O ⧸ F.modulus) :=
  Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne F.modulus)

variable {Δ : ℝ} {D : HighData Δ} (F : SourceData D)

def SourceData.probe (η)  :=
  letI : NeZero (∏P∈F.S,P) := ⟨fixedPrimeProduct_ne_zero F.S F.exclusions.prime⟩
  normalizedProbe F.modulus ⊤ F.S F.maximal D.ell 1 2 (fun _=>F.w) F.W F.W η

theorem SourceData.probe_low
    (loss : ℝ) (hloss : 0<loss) (η) :
    F.probe η=O[atTop] fun Z : ℝ=>Z^(3/16+loss) := normalizedProbe_low F.modulus ⊤ le_top F.S F.exclusions F.maximal 1 2 1 loss
    (by norm_num) (by norm_num) hloss D.ell (fun j=>(D.slots_bounds j).1) D.slots_injective D.slots_sum
    (fun _=>F.w) (fun _=>F.smooth) (fun _=>F.compact) (fun _=>F.support)
    (fun _=>F.bounded) (fun _=>F.nonzero) F.W F.W 1 2 1 2 (by norm_num) (by norm_num)
    F.complex_support F.complex_support F.real F.real F.nonnegative F.nonnegative F.complex_nonzero F.complex_nonzero η
