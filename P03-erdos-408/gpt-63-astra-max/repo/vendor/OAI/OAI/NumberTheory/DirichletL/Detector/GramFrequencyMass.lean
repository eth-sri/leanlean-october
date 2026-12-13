module

public import OAI.NumberTheory.DirichletL.Detector.GramWeightedFrequency
public import OAI.NumberTheory.DirichletL.Detector.GramCanonicalTrivial
public import OAI.NumberTheory.DirichletL.Detector.GramFrequencySummation

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon
open scoped Classical ContDiff
open RayFourExpansion

lemma gramFrequency_image_sum (E : Finset GramFrequency) (f : Eis→ℝ) :
    (∑k∈E.image Subtype.val,f k)=∑k∈E,f k.val :=
  Finset.sum_image fun _ _ _ _ h=>Subtype.val_injective h

theorem canonical_nonexceptional_frequency_sum (A : ℕ) (hA : 2<A) (a₀ b₀ : ℝ)
    (ha₀ : 0<a₀) (hab : a₀<b₀) :
    ∃(J : ℕ)(H₀ : Finset (ℕ×ℕ)),
      ∀(W : ℝ→ℂ)(_hs : Function.support W⊆Set.Icc a₀ b₀)(_hW : ContDiff ℝ ∞ W),
      ∃K : ℝ,0<K ∧ ∀(S : EisIdeals)(hS : ∀p∈S,p.IsMaximal)(σ : RayRing)
      (C : SupportedIdeal)(E : Finset GramFrequency),
      (∀k∈E,¬ExceptionalFrequency S hS C k)→
      ∀(d : Eis)(U : 𝒮ℂ)(v H N : ℝ),0<H→0<N→
        ‖∑k∈E,canonicalLatticeBlock S hS σ C k d W U v (𝒩 ⟮k.val⟯/H) N‖≤
        K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J*
          𝒩 C.val*N^2*H*
          min 1 ((𝒩 (jointFixedModulus S hS)*Ideal.absNorm C.val*H/N)^A) := by
  obtain ⟨J,H₀,hblock⟩ := canonical_nonexceptional_weighted A hA a₀ b₀ ha₀ hab
  obtain ⟨L,hL,hcount⟩ := ProbeGramFrequencySummation.frequency_weighted_sum
  refine ⟨J,H₀,?_⟩
  intro W hs hW
  obtain ⟨K,hK,hblock⟩ := hblock W hs hW
  refine ⟨K*L,mul_pos hK hL,?_⟩
  intro S hS σ C E hE d U v H N hH hN
  have hc := hcount (E.image Subtype.val) H hH <| by
    intro k hk;obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk;exact j.property
  rw [gramFrequency_image_sum] at hc
  let V := K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J*𝒩 C.val*N^2*
    min 1 ((𝒩 (jointFixedModulus S hS)*Ideal.absNorm C.val*H/N)^A)
  have hV : 0≤V := by dsimp [V];positivity
  exact le_trans
    (le_trans
      (norm_sum_le _ _)
      <| Finset.sum_le_sum fun k hk=>hblock S hS σ C k (hE k hk) d U v H N hH hN)
    <| le_of_eq_of_le (Finset.mul_sum ..).symm <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hc hV) <| by ring

theorem canonical_exceptional_frequency_sum (a b M ε : ℝ) (ha : 0<a) (hb : 0≤b)
    (hM : 0≤M) (hε : 0<ε) :
    ∃H₀ : Finset (ℕ×ℕ),∃K : ℝ,0<K ∧
      ∀(W : ℝ→ℂ)(_hcompact : HasCompactSupport W),
      (Function.support W⊆Set.Icc a b)→(∀x,‖W x‖≤M)→
      ∀(U : 𝒮ℂ)(S : EisIdeals)(hS : ∀p∈S,p.IsMaximal)(σ : RayRing)
      (C : SupportedIdeal)(E : Finset GramFrequency),
      (∀k∈E,ExceptionalFrequency S hS C k)→
      ∀(d : Eis)(v H N : ℝ),0<H→0<N→
        ‖∑k∈E,canonicalLatticeBlock S hS σ C k d W U v (𝒩 ⟮k.val⟯/H) N‖≤
        K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*𝒩 C.val*N^2*
          (𝒩 (jointFixedModulus S hS)*Ideal.absNorm C.val)^ε*H ^ᵣ (1/6) := by
  obtain ⟨H₀,K,hK,hblock⟩ := canonical_trivial_block a b M ha hb hM 2
  obtain ⟨L,hL,hcount⟩ := ProbeGramFrequencySummation.exceptional_frequency_weighted_sum ε hε
  refine ⟨H₀,K*L,mul_pos hK hL,?_⟩
  intro W hcompact hs hW U S hS σ C E hE d v H N hH hN
  have hc := hcount (exceptionalModulus S hS C) (exceptionalModulus_nonzero S hS C)
    (E.image Subtype.val) H hH
    (by intro k hk;obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk;exact j.property)
    <| by intro k hk;obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk;exact hE j hj
  rw [gramFrequency_image_sum,exceptionalModulus_norm,Nat.cast_mul] at hc
  let V := K*H₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*𝒩 C.val*N^2
  have hV : 0≤V := by dsimp [V];positivity
  have hp (k : GramFrequency) :
      ‖canonicalLatticeBlock S hS σ C k d W U v (𝒩 ⟮k.val⟯/H) N‖≤
        V*(1+𝒩 ⟮k.val⟯/H) ^ᵣ (-2) := by
    have ht : 0≤𝒩 ⟮k.val⟯/H := by positivity
    have hb := hblock W hcompact hs hW U S hS σ C k d N _ v hN ht
    have hpos : 0<1+𝒩 ⟮k.val⟯/H := by positivity
    rw [Real.rpow_neg hpos.le,Real.rpow_two,←div_eq_mul_inv]
    apply le_div_iff₀ (sq_pos_of_pos hpos) |>.mpr
    convert hb using 1 ; dsimp [V] ; ring
  exact le_trans
    (le_trans (norm_sum_le _ _) <| Finset.sum_le_sum fun k _=>hp k)
    <| le_of_eq_of_le (Finset.mul_sum ..).symm <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hc hV) <| by ring

end OAI.SevenEighths.ProbeGramCommon
