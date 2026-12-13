module

public import OAI.NumberTheory.DirichletL.Detector.GramCanonicalSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

section
open scoped Classical

lemma supportedIdealProduct_injective (C : SupportedIdeal) : Function.Injective <| supportedIdealProduct C := by
  intro I J h
  apply Subtype.ext
  exact mul_left_cancel₀ C.property.1 <| congrArg Subtype.val h

variable (F : Finset SupportedIdeal)

def commonPool : Finset SupportedIdeal :=
  (F×ˢF).image fun p=>gcdCommon p.1 p.2

def commonColumns (C : SupportedIdeal) : Finset SupportedIdeal :=
  F.preimage (supportedIdealProduct C) (supportedIdealProduct_injective C).injOn

lemma commonColumns_mem (C I : SupportedIdeal) :
    I∈commonColumns F C ↔ supportedIdealProduct C I∈F := Finset.mem_preimage

def commonTriples : Finset ((_C : SupportedIdeal)×(SupportedIdeal×SupportedIdeal)) :=
  commonPool F |>.sigma fun C=>(commonColumns F C×ˢcommonColumns F C).filter fun p=>IsCoprime p.1.val p.2.val

theorem finite_pair_gcd (f : SupportedIdeal→SupportedIdeal→ℂ) :
    (∑I∈F,∑J∈F,f I J)=
      ∑C∈commonPool F,∑I∈commonColumns F C,∑J∈commonColumns F C,
        if IsCoprime I.val J.val then f (supportedIdealProduct C I) <| supportedIdealProduct C J else 0 := by
  have he : (∑p∈F×ˢF,f p.1 p.2)=
      ∑t∈commonTriples F,f (supportedIdealProduct t.1 t.2.1) (supportedIdealProduct t.1 t.2.2) := by
    apply Finset.sum_bij fun p _=>⟨gcdCommon p.1 p.2,gcdLeft p.1 p.2,gcdRight p.1 p.2⟩
    · intro p hp
      have hl : supportedIdealProduct (gcdCommon p.1 p.2) (gcdLeft p.1 p.2)=p.1 := Subtype.ext <| gcd_common_left _ _
      have hr : supportedIdealProduct (gcdCommon p.1 p.2) (gcdRight p.1 p.2)=p.2 := Subtype.ext <| gcd_common_right _ _
      simp only [commonTriples,Finset.mem_sigma,Finset.mem_filter,Finset.mem_product,commonColumns_mem]
      exact ⟨Finset.mem_image.mpr ⟨p,hp,rfl⟩,⟨by grind,by grind⟩,gcd_residual_coprime _ _⟩
    · intro p hp q hq he
      have hc := congrArg Sigma.fst he
      have hl := congrArg (·.2.1) he
      have hr := congrArg (·.2.2) he
      apply Prod.ext <;> apply Subtype.ext
      · rw [←gcd_common_left p.1 p.2,←gcd_common_left q.1 q.2]
        grind
      · rw [←gcd_common_right p.1 p.2,←gcd_common_right q.1 q.2]
        grind
    · intro t ht
      have ht' : t.1∈commonPool F ∧ (t.2.1∈commonColumns F t.1 ∧ t.2.2∈commonColumns F t.1) ∧ IsCoprime t.2.1.val t.2.2.val := by
        simpa only [commonTriples,Finset.mem_sigma,Finset.mem_filter,Finset.mem_product] using ht
      let u : CoprimeTriple:=⟨(t.1,t.2),ht'.2.2⟩
      refine ⟨(supportedIdealProduct t.1 t.2.1,supportedIdealProduct t.1 t.2.2),?_,?_⟩
      · exact Finset.mem_product.mpr ⟨commonColumns_mem F _ _ |>.mp ht'.2.1.1,commonColumns_mem F _ _ |>.mp ht'.2.1.2⟩
      · exact congrArg (fun p : SupportedIdeal×SupportedIdeal×SupportedIdeal=>(⟨p.1,p.2⟩ : (C : SupportedIdeal)×(SupportedIdeal×SupportedIdeal))) <| congrArg Subtype.val <| gcdTriple_multiply u
    · intro p hp
      have hl : supportedIdealProduct (gcdCommon p.1 p.2) (gcdLeft p.1 p.2)=p.1 := Subtype.ext <| gcd_common_left _ _
      have hr : supportedIdealProduct (gcdCommon p.1 p.2) (gcdRight p.1 p.2)=p.2 := Subtype.ext <| gcd_common_right _ _
      simp only [hl,hr]
  rw [Finset.sum_product] at he
  rw [he,commonTriples,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro C hC
  rw [Finset.sum_filter,Finset.sum_product]

end
open scoped Classical
open ProbePhysical

variable (W : ℝ→ℂ) (hW : HasCompactSupport W) (Y : ℝ) (hY : 0<Y)

lemma commonColumns_window (C : SupportedIdeal) :
    commonColumns (lowGaussColumns W hW Y hY) C=
      lowGaussColumns W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY) := by
  ext I
  rw [commonColumns_mem,lowGaussColumns_mem,lowGaussColumns_mem,common_column_ratio]

theorem original_window_gcd (f : SupportedIdeal→SupportedIdeal→ℂ) :
    (∑I∈lowGaussColumns W hW Y hY,∑J∈lowGaussColumns W hW Y hY,f I J)=
      ∑C∈commonPool <| lowGaussColumns W hW Y hY,
        ∑I∈lowGaussColumns W hW (commonResidualScale C Y) <| commonResidualScale_pos C Y hY,
        ∑J∈lowGaussColumns W hW (commonResidualScale C Y) <| commonResidualScale_pos C Y hY,
        if IsCoprime I.val J.val then f (supportedIdealProduct C I) <| supportedIdealProduct C J else 0 := by
  rw [finite_pair_gcd]
  simp_rw [commonColumns_window]

end OAI.SevenEighths.ProbeGramCommon
