module

public import OAI.NumberTheory.DirichletL.GaussSum.ResidualEquivalence

@[expose] public noncomputable section

namespace OAI

open AddChar Finset ShortDraftLatticeCount NumberField Set

open scoped Classical ContDiff

namespace CanonicalRowCompletion

variable {α β γ:Type*} [Fintype α] [Fintype β] [Fintype γ]

variable (e : α⊕β ≃ γ)

def residualActivePrimes  :=
  Finset.univ.image (fun a =>e (Sum.inl a))

omit [Fintype β] [Fintype γ] in
lemma residualActivePrimes_not_inr (b) :
    e (Sum.inr b)∉residualActivePrimes e := by
  intro h
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp h
  cases e.injective ha

def nonresidualComplementMap : β → {g:γ // g∉residualActivePrimes e} :=
  fun b=>⟨e (Sum.inr b),residualActivePrimes_not_inr e b⟩

noncomputable def nonresidualComplementEquiv :
    β ≃ {g:γ // g∉residualActivePrimes e} :=
  Equiv.ofBijective (nonresidualComplementMap e) (by
      constructor
      · intro a b hab
        exact Sum.inr.inj (e.injective (congrArg Subtype.val hab))
      · intro g
        obtain ⟨x,hx⟩:=e.surjective g.val
        cases x with
        | inl a=>
          exact (g.property (Finset.mem_image.mpr ⟨a,Finset.mem_univ a,hx⟩)).elim
        | inr b=>exact ⟨b,Subtype.ext hx⟩)

omit [Fintype β] [Fintype γ] in
lemma nonresidualComplementEquiv_val (b) :
    (nonresidualComplementEquiv e b).val=e (Sum.inr b) := rfl

omit [Fintype β] [Fintype γ] in
lemma complementActive_image (B:Finset β) :
    (B.map (nonresidualComplementEquiv e).toEmbedding).image Subtype.val=
      B.image (fun b=>e (Sum.inr b)) := by
  simp only [Finset.map_eq_image,Finset.image_image,Function.comp_def,
    Equiv.toEmbedding_apply,nonresidualComplementEquiv_val]

variable (z : γ → ℂ)

lemma inactive_product_nonresidual (B) :
    ∏g∈ Finset.univ \
      B.map (nonresidualComplementEquiv e).toEmbedding,z g.val =
      ∏b∈ Finset.univ \B,z (e (Sum.inr b)) := by
  symm
  apply Finset.prod_equiv (nonresidualComplementEquiv e)
  · simp
  · intro b hb
    rfl

theorem inactive_weight_nonresidual_subsets
    (hz:∀a,z (e (Sum.inl a))=0) (F:Finset γ → ℂ) :
    ∑A:Finset γ,(∏g∈(Finset.univ:Finset γ)\A,z g)*F A =
      ∑B:Finset β,(∏b∈(Finset.univ:Finset β)\B,z (e (Sum.inr b)))*
        F (residualActivePrimes e∪B.image (fun b=>e (Sum.inr b))) := by
  rw [CompletedGauss.inactive_weight_optional_active (residualActivePrimes e) z (by
      intro g hg
      obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hg
      exact hz a) F]
  symm
  apply Fintype.sum_equiv (nonresidualComplementEquiv e).finsetCongr
  intro B
  change _=(∏g∈Finset.univ\
    B.map (nonresidualComplementEquiv e).toEmbedding,z g.val)*
    F (residualActivePrimes e∪(B.map (nonresidualComplementEquiv e).toEmbedding).image Subtype.val)
  rw [inactive_product_nonresidual,complementActive_image]

end CanonicalRowCompletion

namespace CanonicalRowCompletion

lemma normTwistedSource_contDiff (W) (a b) (ha:0<a)
    (hs:Function.support W⊆Set.Icc a b) (hW:ContDiff ℝ ∞ W) (t) :
    ContDiff ℝ ∞ (CompletedHeight.normTwistedSource W t) := by
  rw [←show CompletedHeight.uniformTwistedSchwartz W a b ha hs hW t = CompletedHeight.normTwistedSource W t by
      funext x
      exact CompletedHeight.uniformTwistedSchwartz_apply W a b ha hs hW t x]
  fun_prop

variable {α β γ:Type*} [Fintype α] [Fintype β] [Fintype γ]

variable (e : α⊕β ≃ γ) (B : Finset β)

def completeActiveSet  :=
  residualActivePrimes e∪B.image (fun b=>e (Sum.inr b))

omit [Fintype γ] in
lemma optionalPrimeActive_completeActiveSet :
    optionalPrimeActive e (completeActiveSet e B)=B := by
  ext b
  rw [mem_optionalPrimeActive]
  change e _∈residualActivePrimes e∪B.image (fun b=>e _) ↔ b∈B
  simp only [Finset.mem_union,residualActivePrimes_not_inr,false_or,Finset.mem_image]
  simp

noncomputable def selectedActiveEquiv :
    α⊕B ≃ completeActiveSet e B := by
  let t : B ≃ optionalPrimeActive e (completeActiveSet e B):={
    toFun:=fun b=>⟨b.val,by simpa only [optionalPrimeActive_completeActiveSet] using b.property⟩
    invFun:=fun b=>⟨b.val,by simpa only [optionalPrimeActive_completeActiveSet] using b.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  exact (Equiv.sumCongr (Equiv.refl _) t).trans
    (activePrimeUnionEquiv e (completeActiveSet e B) (fun a => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩)))

end CanonicalRowCompletion

namespace CanonicalRowCompletion.ActualFiber

open CanonicalQuadraticSieve

variable (q : ℕ) (m : Eis)

def maskElement  := m*excludedGenerator (reflectionExcludedPrimes q)

def maskIdeal (F)  := Ideal.span {maskElement q m}*F

lemma maskElement_ne_zero (hm:m≠0) : maskElement q m≠0 :=
  mul_ne_zero hm (reflectionExcludedGenerator_ne_zero q)

lemma mask_bad (F) : ∀P∈fixedBadPrimes,P∣maskIdeal q m F :=
  by
      intro P hP
      exact excluded_prime_dvd_row_mask q m F P (reflectionExcludedPrimes_bad q hP)
